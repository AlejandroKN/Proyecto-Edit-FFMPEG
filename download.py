import customtkinter as ctk
from tkinter import filedialog, messagebox
import tkinter as tk
import subprocess
import threading
import os
import re
import json
import tempfile
import shutil
import uuid
import sys
import traceback
import datetime
from PIL import Image, ImageTk

try:
    from tkinterdnd2 import TkinterDnD, DND_FILES
    DND_SUPPORTED = True
except ImportError:
    DND_SUPPORTED = False

if DND_SUPPORTED:
    class AppBase(ctk.CTk, TkinterDnD.DnDWrapper):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.TkdndVersion = TkinterDnD._require(self)
else:
    class AppBase(ctk.CTk):
        pass

ctk.set_appearance_mode("Dark")

# --- DICCIONARIO DE TEMAS COMPRIMIDO ---
TEMAS = {
    "Cyberpunk": {"bg": "#09090B", "panel": "#13131A", "text": "white", "accent_main": "#08F7FE", "accent_sec": "#FE53BB", "accent_warn": "#F5D300", "danger": "#FF003C"},
    "Ocean": {"bg": "#001219", "panel": "#002B36", "text": "#E0FBFC", "accent_main": "#00B4D8", "accent_sec": "#0077B6", "accent_warn": "#90E0EF", "danger": "#FF4D6D"},
    "Bosque": {"bg": "#0B160B", "panel": "#142614", "text": "#E9F5DB", "accent_main": "#70E000", "accent_sec": "#2B9348", "accent_warn": "#CCFF33", "danger": "#D90429"},
    "Black": {"bg": "#000000", "panel": "#0A0A0A", "text": "#FFFFFF", "accent_main": "#FFFFFF", "accent_sec": "#333333", "accent_warn": "#AAAAAA", "danger": "#FF3333"},
    "Dracula": {"bg": "#282A36", "panel": "#44475A", "text": "#F8F8F2", "accent_main": "#BD93F9", "accent_sec": "#FF79C6", "accent_warn": "#F1FA8C", "danger": "#FF5555"},
    "RetroWave": {"bg": "#110022", "panel": "#220044", "text": "#FFFFFF", "accent_main": "#00FFFF", "accent_sec": "#FF00FF", "accent_warn": "#FF9900", "danger": "#FF0044"},
    "Sunset": {"bg": "#1A0B2E", "panel": "#2D1445", "text": "#FFE5B4", "accent_main": "#FF7B54", "accent_sec": "#E05D5D", "accent_warn": "#FFB26B", "danger": "#C21010"},
    "Hacker": {"bg": "#000000", "panel": "#051005", "text": "#00FF00", "accent_main": "#00FF00", "accent_sec": "#008800", "accent_warn": "#AAFF00", "danger": "#FF0000"},
    "Normal": {"bg": "#242424", "panel": "#2B2B2B", "text": "#FFFFFF", "accent_main": "#3B8ED0", "accent_sec": "#1F6AA5", "accent_warn": "#2FA572", "danger": "#CC0000"}
}

class ToolTip:
    def __init__(self, widget, get_text_func, app_ref):
        self.widget = widget
        self.get_text_func = get_text_func
        self.app = app_ref
        self.tw = None
        self.widget.bind("<Enter>", self.enter)
        self.widget.bind("<Leave>", self.leave)

    def enter(self, event=None):
        x = event.x_root + 15
        y = event.y_root + 10
        self.tw = tk.Toplevel(self.widget)
        self.tw.wm_overrideredirect(True)
        self.tw.wm_geometry(f"+{x}+{y}")
        
        texto = self.get_text_func()
        colores = self.app.colores
        
        label = tk.Label(self.tw, text=texto, justify='left',
                         background=colores["bg"], foreground=colores["accent_main"], 
                         relief='solid', borderwidth=2, highlightbackground=colores["accent_sec"],
                         font=("Consolas", 11, "bold"), padx=10, pady=5)
        label.pack()

    def leave(self, event=None):
        if self.tw:
            self.tw.destroy()
            self.tw = None

class DialogThreadSafe:
    """Diálogo Yes/No diseñado para bloquear hilos de fondo de manera segura usando Tkinter."""
    def __init__(self, parent, title, msg):
        self.parent = parent
        self.title = title
        self.msg = msg
        self.result = False
        self.event = threading.Event()
        
    def show(self):
        self.parent.after(0, self._show)
        self.event.wait()
        return self.result
        
    def _show(self):
        self.result = messagebox.askyesno(self.title, self.msg)
        self.event.set()

class FFmpegEditorPro(AppBase):
    def __init__(self):
        super().__init__()

        self.title("FFmpeg Video Editor Pro")
        self.geometry("960x700") 
        self.minsize(360, 500)
        self.protocol("WM_DELETE_WINDOW", self.cerrar_aplicacion)

        self.input_file = ""
        self.output_dir = ""
        self.base_name_original = "" 
        self.duracion_total_segundos = 0.0
        
        # Estado de Renderizado
        self.cancel_requested = False
        self.current_process = None
        
        # Referencias de la Herramienta JPG
        self.temp_img_path = None
        self.raw_jpg_image = None
        self.jpg_resize_timer = None
        self.jpg_gen_counter = 0  
        self.current_preview_image = None
        
        self.jpg_zoom = 1.0
        self.jpg_pan_x = 0
        self.jpg_pan_y = 0
        self.drag_start_x = 0
        self.drag_start_y = 0
        
        # Variables de Búsqueda
        self.matches_busqueda = []
        self.index_busqueda = -1
        self._current_highlight_entry = None
        
        # Estado Drag & Drop UI (Filas/Nodos)
        self._drag_data = None

        empty_pil = Image.new("RGBA", (10, 10), (0, 0, 0, 0))
        self._empty_image = ctk.CTkImage(light_image=empty_pil, size=(10, 10))
        
        # --- LISTA MAESTRA DE NODOS ---
        self.nodos = []
        
        self.radio_frames = [] 
        self.opciones_jpg_lbls = []
        self.opciones_hd_lbls = []

        self.var_alcance = ctk.StringVar(value="Cortes")
        self.var_alcance_unir = ctk.StringVar(value="Concatenar")
        self.var_metodo = ctk.StringVar(value="Normal")
        self.var_filtro = ctk.StringVar(value="Ninguno")

        self.var_jpg_none = ctk.BooleanVar(value=True)
        self.var_jpg_png = ctk.BooleanVar(value=False)
        self.var_jpg_4k = ctk.BooleanVar(value=False)
        self.var_jpg_sharp = ctk.BooleanVar(value=False)
        self.var_jpg_extreme = ctk.BooleanVar(value=False)

        self.var_hd_upscale = ctk.BooleanVar(value=False)
        self.var_hd_unsharp = ctk.BooleanVar(value=False)
        self.var_hd_denoise = ctk.BooleanVar(value=False)
        self.var_hd_color = ctk.BooleanVar(value=False)
        self.var_hd_deinterlace = ctk.BooleanVar(value=False)
        self.var_hd_stab = ctk.BooleanVar(value=False)
        self.var_hd_60fps = ctk.BooleanVar(value=False)
        self.var_hd_bitrate = ctk.BooleanVar(value=False)

        self.colores = TEMAS["Cyberpunk"]
        self.configure(fg_color=self.colores["bg"])
        
        # --- LÓGICA DE FONDOS ROTATIVOS ---
        self.lista_fondos = []
        self.indice_fondo = 0
        self.lbl_fondo = None
        self.cargar_fondos()
        
        if DND_SUPPORTED:
            self.drop_target_register(DND_FILES)
            self.dnd_bind('<<Drop>>', self.on_drop)

        self.crear_interfaz()
        self.configurar_atajos()
        
        # Atajos de búsqueda
        self.bind("<Control-f>", self.mostrar_barra_busqueda)
        self.bind("<Control-F>", self.mostrar_barra_busqueda)
        
        # Validaciones, gestor de errores y Sesiones
        self.after(200, self.verificar_dependencias)
        self.after(500, self.cargar_sesion)
        
        if not DND_SUPPORTED:
            self.mostrar_error_emergente("Librería Faltante", "La librería 'tkinterdnd2' no está instalada.\nLa función de Arrastrar y Soltar estará desactivada.\n\nPuedes instalarla ejecutando:\npip install tkinterdnd2")

    # ==========================================
    #      SISTEMA DE FONDOS ROTATIVOS
    # ==========================================
    def cargar_fondos(self):
        directorio_actual = os.getcwd()
        try:
            for archivo in os.listdir(directorio_actual):
                if archivo.lower().endswith(('.png', '.jpg', '.jpeg', '.webp', '.bmp')):
                    self.lista_fondos.append(os.path.join(directorio_actual, archivo))
        except Exception:
            pass

        if self.lista_fondos:
            self.lbl_fondo = ctk.CTkLabel(self, text="")
            self.lbl_fondo.place(x=0, y=0, relwidth=1, relheight=1)
            self.lbl_fondo.lower()
            self.configure(fg_color="transparent")
            self.cambiar_fondo()

    def cambiar_fondo(self):
        if not self.lista_fondos:
            return
            
        ruta_imagen = self.lista_fondos[self.indice_fondo]
        try:
            img = Image.open(ruta_imagen)
            w = max(self.winfo_width(), 960)
            h = max(self.winfo_height(), 700)
            
            # Recortar la imagen para que encaje perfecto sin deformarse (estilo "cover")
            img_ratio = img.width / img.height
            win_ratio = w / h
            if img_ratio > win_ratio:
                new_w = int(h * img_ratio)
                img = img.resize((new_w, h), Image.LANCZOS)
                left = (new_w - w) // 2
                img = img.crop((left, 0, left + w, h))
            else:
                new_h = int(w / img_ratio)
                img = img.resize((w, new_h), Image.LANCZOS)
                top = (new_h - h) // 2
                img = img.crop((0, top, w, top + h))
                
            img_ctk = ctk.CTkImage(light_image=img, dark_image=img, size=(w, h))
            self.lbl_fondo.configure(image=img_ctk)
            self.lbl_fondo.lower() # Mantenerlo siempre al fondo
        except Exception as e:
            pass
            
        self.indice_fondo = (self.indice_fondo + 1) % len(self.lista_fondos)
        # 3000 ms = 3 segundos
        self.after(3000, self.cambiar_fondo)

    # ==========================================
    #      SISTEMA DE ERRORES EMERGENTES Y SESIONES
    # ==========================================
    def mostrar_error_emergente(self, titulo, mensaje):
        self.after(0, lambda: messagebox.showerror(titulo, mensaje))
        
    def verificar_dependencias(self):
        try:
            subprocess.run(["ffmpeg", "-version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
        except FileNotFoundError:
            self.mostrar_error_emergente("Error Crítico de Sistema", "No se encontró 'ffmpeg' instalado o configurado en tu PC.\n\nEl programa no podrá renderizar ningún video hasta que instales FFmpeg y lo agregues a las variables de entorno (PATH).")
            
        try:
            subprocess.run(["ffprobe", "-version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
        except FileNotFoundError:
            self.after(500, lambda: messagebox.showwarning("Advertencia del Sistema", "No se encontró 'ffprobe' en tu PC.\n\nEl programa seguirá funcionando, pero no podrá calcular el tiempo total de los videos ni la barra de progreso será precisa."))

    def guardar_sesion(self):
        sesion = {
            "input_file": self.input_file,
            "output_dir": self.output_dir,
            "filtro": self.var_filtro.get(),
            "metodo": self.var_metodo.get(),
            "alcance": self.var_alcance.get(),
            "alcance_unir": self.var_alcance_unir.get(),
            "nodos": []
        }
        for n in self.nodos:
            n_data = {
                "tipo_nodo": n["tipo_nodo"],
                "filtro": n.get("filtro", "Ninguno"),
                "metodo": n.get("metodo", "Normal"),
                "hd_opts": n.get("hd_opts", {}),
                "salida": n["salida"].get() if "salida" in n else ""
            }
            if n["tipo_nodo"] == "corte":
                n_data["ini"] = n["inicio"].get()
                n_data["fin"] = n["fin"].get()
            elif n["tipo_nodo"] == "completo":
                n_data["archivos"] = [{"input": e["entry_in"].get(), "salida": e["entry_out"].get()} for e in n["lista_archivos"]]
            elif n["tipo_nodo"] == "concat":
                n_data["archivos"] = [e["entry"].get() for e in n["lista_archivos"]]
            elif n["tipo_nodo"] == "puente":
                n_data["pares"] = [{"in": p["in"].get(), "out": p["out"].get()} for p in n["pares"]]
                
            sesion["nodos"].append(n_data)
            
        try:
            with open("sesion_ffmpeg.json", "w", encoding="utf-8") as f:
                json.dump(sesion, f, indent=4)
        except: pass

    def cargar_sesion(self):
        if not os.path.exists("sesion_ffmpeg.json"): return
        try:
            with open("sesion_ffmpeg.json", "r", encoding="utf-8") as f:
                sesion = json.load(f)
            
            if not sesion.get("nodos") and not sesion.get("input_file"): return
            
            if messagebox.askyesno("Restaurar Sesión", "Se detectó una sesión anterior guardada.\n\n¿Deseas restaurar los archivos, nodos y configuración en los que estabas trabajando?"):
                self.reiniciar_interfaz() 
                
                if sesion.get("input_file") and os.path.exists(sesion["input_file"]):
                    self.cargar_archivo_unico(sesion["input_file"])
                
                self.var_filtro.set(sesion.get("filtro", "Ninguno"))
                self.var_metodo.set(sesion.get("metodo", "Normal"))
                self.var_alcance.set(sesion.get("alcance", "Cortes"))
                self.var_alcance_unir.set(sesion.get("alcance_unir", "Concatenar"))
                self.al_cambiar_filtro(self.var_filtro.get())
                
                for f in self.nodos: f["frame"].destroy()
                self.nodos.clear()
                
                for n_data in sesion.get("nodos", []):
                    t = n_data.get("tipo_nodo")
                    if t == "corte":
                        self.agregar_nodo_corte(restored_data=n_data)
                    elif t == "completo":
                        self.agregar_nodo_completo(restored_data=n_data)
                    elif t == "concat":
                        self.agregar_nodo_concat(restored_data=n_data)
                    elif t == "puente":
                        self.agregar_nodo_puente(restored_data=n_data)
                            
        except Exception as e:
            print(f"Error restaurando sesión: {e}")

    def cerrar_aplicacion(self):
        self.guardar_sesion()
        try: self.consola_window.destroy()
        except: pass
        try: self.jpg_window.destroy()
        except: pass
        self.destroy()

    # ==========================================
    #      FUNCIONES DE SOPORTE E INTERFAZ
    # ==========================================
    def limpiar_nombre_archivo(self, nombre):
        """Limpia el nombre de caracteres especiales prohibidos pero mantiene formato seguro y acentos."""
        nombre_limpio = re.sub(r'[\\/*?:"<>|]', "", nombre)
        nombre_limpio = re.sub(r'[^\w\s\.\-ñÑáéíóúÁÉÍÓÚüÜ]', '_', nombre_limpio)
        return nombre_limpio.strip()

    # --- Lógica de Arrastrar y Soltar para Reordenar Nodos ---
    def _iniciar_arrastre(self, event, frame_item, lbl_widget):
        item_dict = next((i for i in self.nodos if i["frame"] == frame_item), None)
        self._drag_data = {"item": item_dict, "start_y": event.y_root, "widget": lbl_widget}
        lbl_widget.configure(text_color=self.colores["accent_warn"]) 

    def _arrastrando(self, event):
        if not getattr(self, '_drag_data', None): return
        # Efecto visual ligero

    def _soltar_arrastre(self, event):
        if not getattr(self, '_drag_data', None) or not self._drag_data.get("item"): return
        item = self._drag_data["item"]
        widget = self._drag_data["widget"]
        widget.configure(text_color=self.colores["accent_sec"]) 
        
        drop_y = event.y_root
        
        coords = [(f["frame"].winfo_rooty(), f) for f in self.nodos]
        coords.sort(key=lambda x: x[0])
        
        new_idx = len(self.nodos) - 1
        for i, (y, f) in enumerate(coords):
            height = f["frame"].winfo_height()
            if drop_y < y + (height // 2):
                new_idx = i
                break
                
        old_idx = self.nodos.index(item)
        if old_idx != new_idx:
            self.nodos.insert(new_idx, self.nodos.pop(old_idx))
            
            # Reempaquetar todo para actualizar el orden visual
            for f in self.nodos:
                f["frame"].pack_forget()
            for f in self.nodos:
                f["frame"].pack(pady=4, fill="x", padx=5)
                    
        self._drag_data = None

    def crear_radio_con_info(self, parent, text, value, cmd):
        frame = ctk.CTkFrame(parent, fg_color="transparent")
        rb = ctk.CTkRadioButton(frame, text=text, variable=self.var_metodo, value=value, 
                                font=("Arial", 11, "bold"), text_color="white")
        rb.pack(side="left")
        
        lbl_i = ctk.CTkLabel(frame, text="ℹ", font=("Consolas", 10, "bold"), cursor="hand2")
        lbl_i.pack(side="left", anchor="n", padx=(2, 0), pady=(0, 5)) 
        
        ToolTip(lbl_i, lambda t=text, c=cmd: f"Ejemplo CMD ({t}):\n{c}", self)
        frame.pack(side="left", padx=(0, 5))
        
        self.radio_frames.append((rb, lbl_i))

    def configurar_atajos(self):
        self.bind("<Control-plus>", self.atajo_agregar_nodo)
        self.bind("<Control-=>", self.atajo_agregar_nodo) 
        self.bind("<Control-KP_Add>", self.atajo_agregar_nodo)

    def atajo_agregar_nodo(self, event=None):
        if self.var_filtro.get() == "Unir":
            if self.var_alcance_unir.get() == "Concatenar":
                self.agregar_nodo_concat()
            else:
                self.agregar_nodo_puente()
        elif self.var_alcance.get() == "Cortes":
            self.agregar_nodo_corte()
        else:
            self.agregar_nodo_completo()

    # ==========================================
    #           SISTEMA DE BÚSQUEDA UI
    # ==========================================
    def mostrar_barra_busqueda(self, event=None):
        self.frame_busqueda.place(relx=0.95, rely=0.05, anchor="ne")
        self.entry_busqueda.focus_set()

    def ocultar_barra_busqueda(self):
        self.frame_busqueda.place_forget()
        self._limpiar_resaltados()
        self.entry_busqueda.delete(0, 'end')
        self.lbl_resultados.configure(text="0/0")
        self.matches_busqueda = []
        self.index_busqueda = -1

    def _obtener_entradas_busqueda(self):
        entradas = []
        for n in self.nodos:
            if "salida" in n: entradas.append((n["salida"], n["frame"]))
            if "input" in n: entradas.append((n["input"], n["frame"]))
            if "lista_archivos" in n:
                for f in n["lista_archivos"]: 
                    if "entry" in f: entradas.append((f["entry"], n["frame"]))
                    if "entry_in" in f: entradas.append((f["entry_in"], n["frame"]))
                    if "entry_out" in f: entradas.append((f["entry_out"], n["frame"]))
        return entradas

    def ejecutar_busqueda(self, event=None):
        self._limpiar_resaltados()
        query = self.entry_busqueda.get().lower()
        self.matches_busqueda = []
        self.index_busqueda = -1

        if not query:
            self.lbl_resultados.configure(text="0/0")
            return

        entradas = self._obtener_entradas_busqueda()
        for entry, frame in entradas:
            val = entry.get().lower()
            if query in val:
                self.matches_busqueda.append((entry, frame))

        if self.matches_busqueda:
            self.index_busqueda = 0
            self._resaltar_match()
        else:
            self.lbl_resultados.configure(text="0/0")

    def siguiente_busqueda(self, event=None):
        if not self.matches_busqueda: return
        self._limpiar_resaltados()
        self.index_busqueda = (self.index_busqueda + 1) % len(self.matches_busqueda)
        self._resaltar_match()

    def anterior_busqueda(self, event=None):
        if not self.matches_busqueda: return
        self._limpiar_resaltados()
        self.index_busqueda = (self.index_busqueda - 1) % len(self.matches_busqueda)
        self._resaltar_match()

    def _resaltar_match(self):
        if self.index_busqueda < 0 or self.index_busqueda >= len(self.matches_busqueda): return
        entry, frame = self.matches_busqueda[self.index_busqueda]
        
        self._current_highlight_entry = entry
        entry.configure(border_color=self.colores["accent_warn"], border_width=2)
        self.lbl_resultados.configure(text=f"{self.index_busqueda + 1}/{len(self.matches_busqueda)}")
        self.scroll_to_view(frame, self.scroll_nodos)

    def _limpiar_resaltados(self):
        if getattr(self, '_current_highlight_entry', None):
            try:
                self._current_highlight_entry.configure(border_color=self.colores["accent_main"])
            except Exception:
                pass
            self._current_highlight_entry = None


    # ==========================================
    #           CREACIÓN DE INTERFAZ
    # ==========================================
    def crear_interfaz(self):
        self.frame_top_bar = ctk.CTkFrame(self, fg_color="transparent")
        self.frame_top_bar.pack(fill="x", padx=10, pady=(10, 0))
        
        self.lbl_main_title = ctk.CTkLabel(self.frame_top_bar, text="FFMPEG PRO (PRUEBA)", font=("Consolas", 15, "bold"), text_color=self.colores["accent_warn"])
        self.lbl_main_title.pack(side="left", padx=5)

        self.btn_recargar = ctk.CTkButton(self.frame_top_bar, text="🔄 RESET", width=60, font=("Arial", 11, "bold"), 
                                          command=self.reiniciar_interfaz)
        self.btn_recargar.pack(side="right", padx=(5, 0))

        lista_temas = list(TEMAS.keys())
        self.tema_selector = ctk.CTkOptionMenu(self.frame_top_bar, values=lista_temas,
                                               command=self.cambiar_tema, font=("Arial", 11, "bold"), width=110)
        self.tema_selector.set("Cyberpunk")
        self.tema_selector.pack(side="right", padx=5)

        self.frame_top = ctk.CTkFrame(self, fg_color=self.colores["panel"], corner_radius=8)
        self.frame_top.pack(fill="both", expand=True, padx=10, pady=(5, 5))

        self.frame_bottom = ctk.CTkFrame(self, fg_color=self.colores["panel"], corner_radius=8)
        self.frame_bottom.pack(fill="x", padx=10, pady=(0, 10))

        self.frame_seccion1 = ctk.CTkFrame(self.frame_top, fg_color="transparent")
        self.frame_seccion1.pack(fill="x")
        
        self.frame_seccion2 = ctk.CTkFrame(self.frame_top, fg_color="transparent")
        self.frame_seccion2.pack(fill="both", expand=True)

        frame_input = ctk.CTkFrame(self.frame_seccion1, fg_color="transparent")
        frame_input.pack(pady=(15, 0), padx=15, fill="x")
        
        self.lbl_t1 = ctk.CTkLabel(frame_input, text="1. VIDEO (PRUEBA):", font=("Consolas", 14, "bold"), text_color=self.colores["accent_warn"])
        self.lbl_t1.pack(side="left", padx=(0, 5))
        
        self.entry_input = ctk.CTkEntry(frame_input, placeholder_text="Ruta...", 
                                        fg_color=self.colores["bg"], border_color=self.colores["accent_main"], text_color=self.colores["accent_main"])
        self.entry_input.pack(side="left", padx=(0, 5), fill="x", expand=True)
        
        self.btn_input = ctk.CTkButton(frame_input, text="EXPLORAR", width=70, font=("Arial", 11, "bold"),
                                       fg_color=self.colores["accent_main"], text_color="black", hover_color=self.colores["accent_sec"], command=self.seleccionar_archivo)
        self.btn_input.pack(side="right")
        
        self.btn_herramienta_jpg = ctk.CTkButton(frame_input, text="📸 CAPTURA JPG", width=90, font=("Arial", 11, "bold"),
                                                 fg_color=self.colores["accent_sec"], text_color="white", hover_color=self.colores["accent_main"], command=self.abrir_ventana_jpg)
        self.btn_herramienta_jpg.pack(side="right", padx=(0, 10))

        self.frame_info_video = ctk.CTkFrame(self.frame_seccion1, fg_color=self.colores["bg"], corner_radius=5, border_width=1, border_color=self.colores["accent_sec"])
        self.frame_info_video.pack(padx=15, pady=(10, 5), fill="x")
        
        self.lbl_info_video = ctk.CTkLabel(self.frame_info_video, text=">> ESPERANDO SEÑAL DE VIDEO...", font=("Consolas", 11), text_color=self.colores["accent_sec"], justify="left")
        self.lbl_info_video.pack(padx=10, pady=8, fill="x", expand=True)
        self.frame_info_video.bind("<Configure>", lambda e: self.lbl_info_video.configure(wraplength=e.width - 20))

        self.frame_titulo_tiempos = ctk.CTkFrame(self.frame_seccion2, fg_color="transparent")
        self.frame_titulo_tiempos.pack(pady=(10, 0), padx=15, fill="x")
        
        self.frame_left_title = ctk.CTkFrame(self.frame_titulo_tiempos, fg_color="transparent")
        self.frame_left_title.pack(side="left", fill="x", expand=True)

        self.lbl_t2 = ctk.CTkLabel(self.frame_left_title, text="2. TIPO DE NODO:", font=("Consolas", 14, "bold"), text_color=self.colores["accent_warn"])
        self.lbl_t2.pack(side="left")

        self.frame_radios_alcance = ctk.CTkFrame(self.frame_left_title, fg_color="transparent")
        self.frame_radios_alcance.pack(side="left")

        self.rb_cortes = ctk.CTkRadioButton(self.frame_radios_alcance, text="Corte Simple", variable=self.var_alcance, value="Cortes", font=("Arial", 11, "bold"))
        self.rb_cortes.pack(side="left", padx=(10, 5))

        self.frame_rb_completo = ctk.CTkFrame(self.frame_radios_alcance, fg_color="transparent")
        self.rb_completo = ctk.CTkRadioButton(self.frame_rb_completo, text="Lote de Video Completo", variable=self.var_alcance, value="Completo", font=("Arial", 11, "bold"))
        self.rb_completo.pack(side="left")
        self.frame_rb_completo.pack(side="left", padx=(0, 5))
        
        self.frame_radios_alcance_unir = ctk.CTkFrame(self.frame_left_title, fg_color="transparent")
        self.rb_unir_concat = ctk.CTkRadioButton(self.frame_radios_alcance_unir, text="Concatenar", variable=self.var_alcance_unir, value="Concatenar", font=("Arial", 11, "bold"))
        self.rb_unir_concat.pack(side="left", padx=(10, 5))
        self.rb_unir_puente = ctk.CTkRadioButton(self.frame_radios_alcance_unir, text="Por Cortes (Puente)", variable=self.var_alcance_unir, value="Puente", font=("Arial", 11, "bold"))
        self.rb_unir_puente.pack(side="left")

        self.btn_add_time = ctk.CTkButton(self.frame_titulo_tiempos, text="➕ AÑADIR NODO", width=100, height=24, font=("Arial", 11, "bold"),
                                          fg_color=self.colores["accent_sec"], hover_color=self.colores["accent_main"], text_color="white", command=self.atajo_agregar_nodo)
        self.btn_add_time.pack(side="right", padx=10)

        # EL LIENZO MAESTRO PARA LOS NODOS
        self.scroll_nodos = ctk.CTkScrollableFrame(self.frame_seccion2, fg_color=self.colores["bg"])
        self.scroll_nodos.pack(fill="both", expand=True, padx=15, pady=(5, 10))

        # ==========================================
        #           PANEL INFERIOR
        # ==========================================

        self.frame_metodo = ctk.CTkFrame(self.frame_bottom, fg_color="transparent")
        self.frame_metodo.pack(pady=(5, 5), padx=15, fill="x") 

        self.frame_metodo_top = ctk.CTkFrame(self.frame_metodo, fg_color="transparent")
        self.frame_metodo_top.pack(side="top", fill="x", padx=(0, 10))

        self.lbl_t3 = ctk.CTkLabel(self.frame_metodo_top, text="3. MÉTODO Y FILTROS (PRUEBA):", font=("Consolas", 14, "bold"), text_color=self.colores["accent_warn"])
        self.lbl_t3.pack(side="left")

        # PORCENTAJE RESTAURADO EN LA UI PRINCIPAL
        self.lbl_progreso_mini = ctk.CTkLabel(self.frame_metodo_top, text="Global: 0.0%", font=("Consolas", 15, "bold"), text_color=self.colores["accent_main"])
        self.lbl_progreso_mini.pack(side="right")

        self.frame_opciones = ctk.CTkFrame(self.frame_metodo, fg_color="transparent")
        self.frame_opciones.pack(side="top", anchor="w", fill="x", pady=(2, 0)) 

        self.var_metodo = ctk.StringVar(value="Normal")
        
        self.frame_radios_normal = ctk.CTkFrame(self.frame_opciones, fg_color="transparent")
        self.frame_radios_normal.pack(side="left", anchor="w")
        
        self.frame_radios_vr = ctk.CTkFrame(self.frame_opciones, fg_color="transparent")

        cmd_normal = "ffmpeg -i in.mp4 -ss [ini] -to [fin] -c copy [nombre].mp4"
        cmd_rapido = "ffmpeg -ss [ini] -to [fin] -i in.mp4 -c copy [nombre].mp4"
        cmd_preciso = "ffmpeg -ss [ini] -to [fin] -i in.mp4 -c:v libx264 -crf 18 -preset fast -c:a copy [nombre].mp4"
        
        self.crear_radio_con_info(self.frame_radios_normal, "Normal", "Normal", cmd_normal)
        self.crear_radio_con_info(self.frame_radios_normal, "Rápido", "Rapido", cmd_rapido)
        self.crear_radio_con_info(self.frame_radios_normal, "Preciso", "Preciso", cmd_preciso)

        cmd_iny360 = "ffmpeg -i in.mp4 -c copy -movflags use_metadata_tags -metadata:s:v:0 stereo_mode=mono -metadata:s:v:0 spherical=true [nombre].mp4"
        cmd_sbs = "ffmpeg -i in.mp4 -c copy -metadata:s:v:0 stereo_mode=left_right [nombre].mp4"
        cmd_tb = "ffmpeg -i in.mp4 -c copy -metadata:s:v:0 stereo_mode=top_bottom [nombre].mp4"
        cmd_conv360 = "ffmpeg -i in.mp4 -vf v360=fisheye:equirectangular -c:v libx264 -crf 18 [nombre].mp4"
        
        self.crear_radio_con_info(self.frame_radios_vr, "Meta 360", "Meta360", cmd_iny360)
        self.crear_radio_con_info(self.frame_radios_vr, "SBS", "SBS", cmd_sbs)
        self.crear_radio_con_info(self.frame_radios_vr, "Top/Bot", "TopBottom", cmd_tb)
        self.crear_radio_con_info(self.frame_radios_vr, "Conv 360", "Conv360", cmd_conv360)

        # --- OPCIONES DEL PERFIL UNIR ---
        self.frame_radios_unir = ctk.CTkFrame(self.frame_opciones, fg_color="transparent")
        
        cmd_unir_lossless = "ffmpeg -f concat -safe 0 -i list.txt -c copy [nombre].mp4\n\nDetalle: Une al instante sin perder calidad. Requiere misma resolución y códec."
        cmd_unir_filtro = "ffmpeg -i v1.mp4 -i v2.mp4 -filter_complex '[0:v][1:v]concat=n=2:v=1:a=0' [nombre].mp4\n\nDetalle: Permite unir videos distintos. Recodifica el resultado (más lento)."
        
        self.crear_radio_con_info(self.frame_radios_unir, "Copia Directa (Lossless)", "Unir_Lossless", cmd_unir_lossless)
        self.crear_radio_con_info(self.frame_radios_unir, "Re-Render (Filtro)", "Unir_Filtro", cmd_unir_filtro)

        # --- OPCIONES DEL PERFIL HD ---
        self.frame_radios_hd = ctk.CTkFrame(self.frame_opciones, fg_color="transparent")
        
        opciones_hd = [
            ("Escalado 4K", self.var_hd_upscale, "Aplica escalado inteligente con algoritmo Lanczos.\nEj: -vf scale=3840:-1:flags=lanczos"),
            ("Nitidez+", self.var_hd_unsharp, "Realza bordes y detalles finos.\nEj: -vf unsharp=5:5:1.0:5:5:0.0"),
            ("Limpiar Ruido", self.var_hd_denoise, "Reduce grano y artefactos de compresión.\nEj: -vf hqdn3d"),
            ("Color/Contraste", self.var_hd_color, "Revive colores y ajustar contraste.\nEj: -vf eq=saturation=1.2:contrast=1.1"),
            ("Desentrelazar", self.var_hd_deinterlace, "Convierte video entrelazado (rayas) en progresivo.\nEj: -vf yadif"),
            ("Estabilizar", self.var_hd_stab, "Reduce temblores de cámara (Requiere 2 pasadas en FFmpeg)."),
            ("60 FPS", self.var_hd_60fps, "Interpolación de fotogramas para movimiento fluido.\nEj: -vf minterpolate='fps=60'"),
            ("Max Bitrate", self.var_hd_bitrate, "Fuerza la máxima calidad de retención de datos.\nEj: -crf 18 -preset slow")
        ]

        row, col = 0, 0
        for text, var, tooltip_text in opciones_hd:
            f = ctk.CTkFrame(self.frame_radios_hd, fg_color="transparent")
            f.grid(row=row, column=col, padx=(0, 15), pady=(0, 5), sticky="w")
            chk = ctk.CTkCheckBox(f, text=text, variable=var, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18)
            chk.pack(side="left")
            lbl_i = ctk.CTkLabel(f, text="ℹ", font=("Consolas", 10, "bold"), cursor="hand2")
            lbl_i.pack(side="left", padx=(2, 0))
            ToolTip(lbl_i, lambda t=tooltip_text: t, self)
            self.opciones_hd_lbls.append(lbl_i)
            col += 1
            if col > 3:
                col = 0
                row += 1

        self.frame_filtros = ctk.CTkFrame(self.frame_opciones, fg_color="transparent")
        
        self.lbl_filtro = ctk.CTkLabel(self.frame_filtros, text="Filtro:", font=("Consolas", 12, "bold"))
        self.lbl_filtro.pack(side="left", padx=5)

        self.filtro_selector = ctk.CTkOptionMenu(self.frame_filtros, values=["Ninguno", "Espejo Horizontal", "VR", "HD", "Unir" , "linea 678"], variable=self.var_filtro, font=("Arial", 11, "bold"), width=150, command=self.al_cambiar_filtro)
        self.filtro_selector.pack(side="left")

        self.lbl_i_filtro = ctk.CTkLabel(self.frame_filtros, text="ℹ", font=("Consolas", 10, "bold"), cursor="hand2")
        self.lbl_i_filtro.pack(side="left", anchor="n", padx=(5, 0), pady=(0, 5)) 
        ToolTip(self.lbl_i_filtro, lambda: "Espejo: Fuerza renderizado H.264\nVR: Cambia los métodos de recorte a utilidades VR.\nHD: Habilita herramientas de mejora de video.\nUnir: Perfil para concatenar videos.", self)

        # BOTÓN DE RENDERIZADO COMPACTO Y CENTRADO DENTRO DE LA SECCIÓN 3
        self.btn_procesar = ctk.CTkButton(self.frame_bottom, text=">> RENDERIZAR NODOS <<", 
                                          command=self.iniciar_procesamiento, height=30, width=200,
                                          fg_color=self.colores["accent_warn"], text_color="black", hover_color=self.colores["accent_main"], 
                                          font=("Consolas", 14, "bold"), border_width=2, border_color=self.colores["accent_sec"])
        # Su empaquetamiento ahora se hace de forma dinámica en al_cambiar_filtro()

        # --- BARRA DE BÚSQUEDA (OCULTA POR DEFECTO) ---
        self.frame_busqueda = ctk.CTkFrame(self, fg_color=self.colores["panel"], border_width=1, border_color=self.colores["accent_sec"], corner_radius=8)
        
        self.entry_busqueda = ctk.CTkEntry(self.frame_busqueda, width=150, placeholder_text="Buscar nombre...", height=28, fg_color=self.colores["bg"], border_color=self.colores["accent_main"], text_color=self.colores["text"])
        self.entry_busqueda.pack(side="left", padx=(10, 5), pady=5)
        self.entry_busqueda.bind("<KeyRelease>", self.ejecutar_busqueda)
        self.entry_busqueda.bind("<Return>", self.siguiente_busqueda)
        
        self.lbl_resultados = ctk.CTkLabel(self.frame_busqueda, text="0/0", font=("Consolas", 11), text_color=self.colores["text"])
        self.lbl_resultados.pack(side="left", padx=5)
        
        self.btn_busqueda_prev = ctk.CTkButton(self.frame_busqueda, text="↑", width=28, height=28, fg_color=self.colores["accent_sec"], hover_color=self.colores["accent_main"], command=self.anterior_busqueda)
        self.btn_busqueda_prev.pack(side="left", padx=2)
        
        self.btn_busqueda_next = ctk.CTkButton(self.frame_busqueda, text="↓", width=28, height=28, fg_color=self.colores["accent_sec"], hover_color=self.colores["accent_main"], command=self.siguiente_busqueda)
        self.btn_busqueda_next.pack(side="left", padx=2)
        
        self.btn_busqueda_close = ctk.CTkButton(self.frame_busqueda, text="✖", width=28, height=28, fg_color="transparent", hover_color=self.colores["danger"], text_color=self.colores["text"], command=self.ocultar_barra_busqueda)
        self.btn_busqueda_close.pack(side="left", padx=(2, 5))

        self.crear_ventana_consola()
        self.crear_ventana_jpg()
        self.al_cambiar_filtro("Ninguno")
        self.cambiar_tema(self.tema_selector.get())

    # ==========================================
    #           LÓGICA DE UI Y EVENTOS
    # ==========================================
    def al_cambiar_filtro(self, filtro_seleccionado):
        self.btn_add_time.pack(side="right", padx=10)

        self.frame_metodo_top.pack(side="top", fill="x", padx=(0, 10), before=self.frame_opciones)
        self.lbl_t3.configure(text="3. MÉTODO Y FILTROS (PRUEBA):", font=("Consolas", 14, "bold"), text_color=self.colores["accent_warn"])
        self.lbl_filtro.configure(text="Filtro:")

        self.frame_opciones.pack(side="top", anchor="w", fill="x", pady=(2, 0)) 
        
        self.btn_procesar.pack_forget()
        self.btn_procesar.pack(in_=self.frame_opciones, side="right", padx=(10, 15), pady=0)
        
        self.frame_filtros.pack_forget() 
        self.frame_filtros.pack(in_=self.frame_opciones, side="right", anchor="e", padx=(10, 0))

        self.frame_radios_vr.pack_forget()
        self.frame_radios_normal.pack_forget()
        self.frame_radios_hd.pack_forget()
        self.frame_radios_unir.pack_forget()

        if filtro_seleccionado in ["Ninguno", "Espejo Horizontal"]:
            self.frame_radios_normal.pack(side="left", anchor="w")
            if self.var_metodo.get() not in ["Normal", "Rapido", "Preciso"]:
                self.var_metodo.set("Preciso")
                
            self.frame_radios_alcance_unir.pack_forget()
            self.frame_radios_alcance.pack(side="left")
            if self.var_alcance.get() not in ["Cortes", "Completo"]:
                self.var_alcance.set("Cortes")

        elif filtro_seleccionado == "VR":
            self.frame_radios_vr.pack(side="left", anchor="w")
            if self.var_metodo.get() not in ["Meta360", "SBS", "TopBottom", "Conv360"]:
                self.var_metodo.set("Meta360")
                
            self.frame_radios_alcance_unir.pack_forget()
            self.frame_radios_alcance.pack(side="left")

        elif filtro_seleccionado == "HD":
            self.frame_radios_hd.pack(side="left", anchor="w")
            if self.var_metodo.get() != "HD_Mejoras":
                self.var_metodo.set("HD_Mejoras")
                
            self.frame_radios_alcance_unir.pack_forget()
            self.frame_radios_alcance.pack(side="left")
            
        elif filtro_seleccionado == "Unir":
            self.frame_radios_unir.pack(side="left", anchor="w")
            if self.var_metodo.get() not in ["Unir_Lossless", "Unir_Filtro"]:
                self.var_metodo.set("Unir_Lossless")
            self.frame_radios_alcance.pack_forget()
            self.frame_radios_alcance_unir.pack(side="left")

    def scroll_to_view(self, fila_frame, scroll_widget):
        self.after(20, lambda: self._do_scroll_to_view(fila_frame, scroll_widget))

    def _do_scroll_to_view(self, fila_frame, scroll_widget):
        try:
            canvas = scroll_widget._parent_canvas
            inner_frame = scroll_widget._parent_frame
            
            top_frac, bottom_frac = canvas.yview()
            y_offset = fila_frame.winfo_y()
            fila_h = fila_frame.winfo_height()
            inner_h = inner_frame.winfo_height()
            
            if inner_h <= 0: return
            
            widget_top_frac = y_offset / inner_h
            widget_bottom_frac = (y_offset + fila_h) / inner_h
            view_height_frac = bottom_frac - top_frac
            
            if widget_top_frac < top_frac:
                canvas.yview_moveto(max(0.0, widget_top_frac - 0.05))
            elif widget_bottom_frac > bottom_frac:
                canvas.yview_moveto(min(1.0, widget_bottom_frac - view_height_frac + 0.05))
        except Exception:
            pass

    # ==========================================
    #           CREADORES DE NODOS UNIFICADOS
    # ==========================================
    def agregar_nodo_corte(self, event=None, restored_data=None):
        c = self.colores
        fila_frame = ctk.CTkFrame(self.scroll_nodos, fg_color=c["bg"], border_width=1, border_color=c["accent_sec"], corner_radius=6)
        fila_frame.pack(pady=4, fill="x", padx=5) 
        
        lbl_drag = ctk.CTkLabel(fila_frame, text="⣿", cursor="fleur", text_color=c["accent_sec"], font=("Arial", 16))
        lbl_drag.pack(side="left", padx=(5, 5))
        lbl_drag.bind("<ButtonPress-1>", lambda e, f=fila_frame, lbl=lbl_drag: self._iniciar_arrastre(e, f, lbl))
        lbl_drag.bind("<B1-Motion>", self._arrastrando)
        lbl_drag.bind("<ButtonRelease-1>", self._soltar_arrastre)

        lbl_tipo = ctk.CTkLabel(fila_frame, text="✂️ CORTE", font=("Consolas", 11, "bold"), text_color=c["accent_main"], width=85, anchor="w")
        lbl_tipo.pack(side="left", padx=(0, 5))

        ctk.CTkLabel(fila_frame, text="Ini:", font=("Consolas", 10), text_color=c["text"]).pack(side="left", padx=(0,2))
        entry_inicio = ctk.CTkEntry(fila_frame, width=70, placeholder_text="00:00:00", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
        entry_inicio.pack(side="left", padx=(0, 5))

        ctk.CTkLabel(fila_frame, text="Fin:", font=("Consolas", 10), text_color=c["text"]).pack(side="left", padx=(0,2))
        entry_fin = ctk.CTkEntry(fila_frame, width=70, placeholder_text="00:00:00", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
        entry_fin.pack(side="left", padx=(0, 5))

        ctk.CTkLabel(fila_frame, text="Salida:", font=("Consolas", 10), text_color=c["text"]).pack(side="left", padx=(5, 2))
        entry_nombre = ctk.CTkEntry(fila_frame, placeholder_text="ej: corte_final", fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
        entry_nombre.pack(side="left", padx=(0, 5), fill="x", expand=True)

        if restored_data:
            filtro_activo = restored_data.get("filtro", self.var_filtro.get())
            metodo_activo = restored_data.get("metodo", self.var_metodo.get())
            hd_opts_activo = restored_data.get("hd_opts", {})
        else:
            filtro_activo = self.var_filtro.get()
            metodo_activo = self.var_metodo.get()
            hd_opts_activo = {
                "upscale": self.var_hd_upscale.get(), "unsharp": self.var_hd_unsharp.get(),
                "denoise": self.var_hd_denoise.get(), "color": self.var_hd_color.get(),
                "deinterlace": self.var_hd_deinterlace.get(), "stab": self.var_hd_stab.get(),
                "60fps": self.var_hd_60fps.get(), "bitrate": self.var_hd_bitrate.get()
            } if filtro_activo == "HD" else {}

        lbl_perfil = ctk.CTkLabel(fila_frame, text=f"[{filtro_activo}:{metodo_activo}]", font=("Consolas", 10, "bold"), text_color=c["accent_warn"])
        lbl_perfil.pack(side="right", padx=10)

        entry_inicio.bind("<FocusIn>", lambda e, f=fila_frame, s=self.scroll_nodos: self.scroll_to_view(f, s))
        entry_fin.bind("<FocusIn>", lambda e, f=fila_frame, s=self.scroll_nodos: self.scroll_to_view(f, s))
        entry_nombre.bind("<FocusIn>", lambda e, f=fila_frame, s=self.scroll_nodos: self.scroll_to_view(f, s))
        entry_inicio.bind("<FocusOut>", lambda e, w=entry_inicio: self.auto_formatear_al_desenfocar(w))
        entry_fin.bind("<FocusOut>", lambda e, w=entry_fin: self.auto_formatear_al_desenfocar(w))

        if restored_data:
             entry_inicio.insert(0, restored_data.get("ini", ""))
             entry_fin.insert(0, restored_data.get("fin", ""))
             entry_nombre.insert(0, restored_data.get("nom", ""))
        elif self.base_name_original:
             sufijo = len([n for n in self.nodos if n["tipo_nodo"] == "corte"]) + 1
             entry_nombre.insert(0, f"{self.base_name_original}_corte{sufijo}")

        btn_eliminar = ctk.CTkButton(fila_frame, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", font=("Arial", 11, "bold"))
        btn_eliminar.configure(command=lambda f=fila_frame: self.eliminar_nodo(f))
        btn_eliminar.pack(side="right", padx=(0,5)) 

        self.nodos.append({
            "tipo_nodo": "corte", "frame": fila_frame, "inicio": entry_inicio, "fin": entry_fin, 
            "salida": entry_nombre, "btn_del": btn_eliminar, "lbl_drag": lbl_drag,
            "filtro": filtro_activo, "metodo": metodo_activo, "hd_opts": hd_opts_activo, "lbl_perfil": lbl_perfil, "lbl_tipo": lbl_tipo
        })
        self.after(50, self.scroll_nodos._parent_canvas.yview_moveto, 1.0)

    def agregar_nodo_completo(self, event=None, restored_data=None):
        c = self.colores
        nodo_frame = ctk.CTkFrame(self.scroll_nodos, fg_color=c["bg"], border_width=1, border_color=c["accent_sec"], corner_radius=6)
        nodo_frame.pack(pady=6, fill="x", padx=5)

        row1 = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        row1.pack(fill="x", padx=5, pady=(5, 0))
        
        lbl_drag = ctk.CTkLabel(row1, text="⣿", cursor="fleur", text_color=c["accent_sec"], font=("Arial", 16))
        lbl_drag.pack(side="left", padx=(0, 5))
        lbl_drag.bind("<ButtonPress-1>", lambda e, f=nodo_frame, lbl=lbl_drag: self._iniciar_arrastre(e, f, lbl))
        lbl_drag.bind("<B1-Motion>", self._arrastrando)
        lbl_drag.bind("<ButtonRelease-1>", self._soltar_arrastre)

        lbl_tipo = ctk.CTkLabel(row1, text="🎞️ LOTE COMPLETO", font=("Consolas", 11, "bold"), text_color=c["accent_main"], width=120, anchor="w")
        lbl_tipo.pack(side="left", padx=(0, 10))

        if restored_data:
            filtro_activo = restored_data.get("filtro", self.var_filtro.get())
            metodo_activo = restored_data.get("metodo", self.var_metodo.get())
            hd_opts_activo = restored_data.get("hd_opts", {})
        else:
            filtro_activo = self.var_filtro.get()
            metodo_activo = self.var_metodo.get()
            hd_opts_activo = {
                "upscale": self.var_hd_upscale.get(), "unsharp": self.var_hd_unsharp.get(),
                "denoise": self.var_hd_denoise.get(), "color": self.var_hd_color.get(),
                "deinterlace": self.var_hd_deinterlace.get(), "stab": self.var_hd_stab.get(),
                "60fps": self.var_hd_60fps.get(), "bitrate": self.var_hd_bitrate.get()
            } if filtro_activo == "HD" else {}

        lbl_perfil = ctk.CTkLabel(row1, text=f"[{filtro_activo}:{metodo_activo}]", font=("Consolas", 10, "bold"), text_color=c["accent_warn"])
        lbl_perfil.pack(side="right", padx=10)

        btn_eliminar = ctk.CTkButton(row1, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", font=("Arial", 11, "bold"))
        btn_eliminar.configure(command=lambda f=nodo_frame: self.eliminar_nodo(f))
        btn_eliminar.pack(side="right", padx=(0,5))

        files_frame = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        files_frame.pack(fill="x", padx=10, pady=(5, 5))
        
        lista_archivos_entries = []
        
        def add_file(in_path="", out_name=""):
            r = ctk.CTkFrame(files_frame, fg_color="transparent")
            r.pack(fill="x", pady=2)
            ctk.CTkLabel(r, text="└> IN:", font=("Consolas", 10), text_color=c["text"]).pack(side="left", padx=(5, 2))
            e_in = ctk.CTkEntry(r, placeholder_text="Ruta origen...", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
            e_in.pack(side="left", fill="x", expand=True, padx=(0,5))
            
            ctk.CTkLabel(r, text="OUT:", font=("Consolas", 10), text_color=c["text"]).pack(side="left", padx=(5, 2))
            e_out = ctk.CTkEntry(r, width=120, placeholder_text="Nombre salida...", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
            e_out.pack(side="left", padx=(0,5))
            
            if in_path: e_in.insert(0, in_path)
            if out_name: e_out.insert(0, out_name)
            
            def _explorar():
                rutas = filedialog.askopenfilenames(title="Seleccionar Video", filetypes=[("Video", "*.mp4 *.avi *.mkv *.mov"), ("Todos los archivos", "*.*")])
                if rutas:
                    e_in.delete(0, 'end')
                    e_in.insert(0, rutas[0])
                    sufijo = "_procesado" if filtro_activo == "Ninguno" else f"_{metodo_activo}"
                    e_out.delete(0, 'end')
                    e_out.insert(0, f"{os.path.splitext(os.path.basename(rutas[0]))[0]}{sufijo}")
                    for ruta_extra in rutas[1:]:
                        add_file(ruta_extra, f"{os.path.splitext(os.path.basename(ruta_extra))[0]}{sufijo}")
                        
            ctk.CTkButton(r, text="📁", width=28, height=26, fg_color=c["accent_sec"], hover_color=c["accent_main"], command=_explorar).pack(side="left", padx=(5,0))
            btn_rm = ctk.CTkButton(r, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", command=lambda: remove_file(r, e_in))
            btn_rm.pack(side="left", padx=(5,0))
            
            lista_archivos_entries.append({"entry_in": e_in, "entry_out": e_out, "row": r, "btn_rm": btn_rm})
            
        def remove_file(r, e_in):
            r.destroy()
            for item in lista_archivos_entries:
                if item["entry_in"] == e_in:
                    lista_archivos_entries.remove(item)
                    break

        btn_add = ctk.CTkButton(nodo_frame, text="+ Añadir Archivo", fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color="white", width=120, command=lambda: add_file())
        btn_add.pack(pady=(0, 10), padx=30, anchor="w")
        
        if restored_data and restored_data.get("archivos"):
            for a in restored_data["archivos"]: add_file(a.get("input",""), a.get("salida",""))
        else:
            add_file()

        self.nodos.append({
            "tipo_nodo": "completo", "frame": nodo_frame,
            "lista_archivos": lista_archivos_entries, "add_file_func": add_file,
            "filtro": filtro_activo, "metodo": metodo_activo, "hd_opts": hd_opts_activo,
            "btn_del": btn_eliminar, "lbl_drag": lbl_drag, "lbl_perfil": lbl_perfil, "lbl_tipo": lbl_tipo
        })
        self.after(50, self.scroll_nodos._parent_canvas.yview_moveto, 1.0)

    def agregar_nodo_concat(self, event=None, restored_data=None):
        c = self.colores
        nodo_frame = ctk.CTkFrame(self.scroll_nodos, fg_color=c["bg"], border_width=1, border_color=c["accent_sec"], corner_radius=6)
        nodo_frame.pack(pady=6, fill="x", padx=5)
        
        row1 = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        row1.pack(fill="x", padx=5, pady=(5, 0))
        
        lbl_drag = ctk.CTkLabel(row1, text="⣿", cursor="fleur", text_color=c["accent_sec"], font=("Arial", 16))
        lbl_drag.pack(side="left", padx=(0, 5))
        lbl_drag.bind("<ButtonPress-1>", lambda e, f=nodo_frame, lbl=lbl_drag: self._iniciar_arrastre(e, f, lbl))
        lbl_drag.bind("<B1-Motion>", self._arrastrando)
        lbl_drag.bind("<ButtonRelease-1>", self._soltar_arrastre)

        lbl_tipo = ctk.CTkLabel(row1, text="🔗 CONCATENAR", font=("Consolas", 11, "bold"), text_color=c["accent_main"], width=85, anchor="w")
        lbl_tipo.pack(side="left", padx=(0, 10))

        ctk.CTkLabel(row1, text="Salida:", font=("Consolas", 10, "bold"), text_color=c["accent_main"]).pack(side="left", padx=(5, 2))
        entry_salida = ctk.CTkEntry(row1, placeholder_text="ej: union_final", fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
        entry_salida.pack(side="left", padx=(0, 5), fill="x", expand=True)

        if restored_data:
            filtro_activo = restored_data.get("filtro", "Unir")
            metodo_activo = restored_data.get("metodo", self.var_metodo.get() if self.var_filtro.get() == "Unir" else "Unir_Lossless")
            entry_salida.insert(0, restored_data.get("salida", ""))
        else:
            filtro_activo = "Unir"
            metodo_activo = self.var_metodo.get() if self.var_filtro.get() == "Unir" else "Unir_Lossless"

        lbl_perfil = ctk.CTkLabel(row1, text=f"[{filtro_activo}:{metodo_activo}]", font=("Consolas", 10, "bold"), text_color=c["accent_warn"])
        lbl_perfil.pack(side="right", padx=10)

        btn_eliminar = ctk.CTkButton(row1, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", font=("Arial", 11, "bold"))
        btn_eliminar.configure(command=lambda f=nodo_frame: self.eliminar_nodo(f))
        btn_eliminar.pack(side="right", padx=(0,5))

        files_frame = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        files_frame.pack(fill="x", padx=10, pady=(5, 5))
        
        lista_archivos_entries = []
        
        def add_file(path=""):
            r = ctk.CTkFrame(files_frame, fg_color="transparent")
            r.pack(fill="x", pady=2)
            ctk.CTkLabel(r, text="└>").pack(side="left", padx=(5, 5))
            e = ctk.CTkEntry(r, placeholder_text="Ruta del video MP4...", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
            e.pack(side="left", fill="x", expand=True)
            if path: e.insert(0, path)
            
            def _explorar():
                rutas = filedialog.askopenfilenames(title="Seleccionar Video", filetypes=[("Video", "*.mp4 *.avi *.mkv *.mov")])
                if rutas:
                    e.delete(0, 'end')
                    e.insert(0, rutas[0])
                    for ruta_extra in rutas[1:]:
                        add_file(ruta_extra)
                        
            ctk.CTkButton(r, text="📁", width=28, height=26, fg_color=c["accent_sec"], hover_color=c["accent_main"], command=_explorar).pack(side="left", padx=(5,0))
            btn_rm = ctk.CTkButton(r, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", command=lambda: remove_file(r, e))
            btn_rm.pack(side="left", padx=(5,0))
            
            lista_archivos_entries.append({"entry": e, "row": r, "btn_rm": btn_rm})
            
        def remove_file(r, e):
            r.destroy()
            for item in lista_archivos_entries:
                if item["entry"] == e:
                    lista_archivos_entries.remove(item)
                    break

        btn_add = ctk.CTkButton(nodo_frame, text="+ Añadir Archivo", fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color="white", width=120, command=lambda: add_file())
        btn_add.pack(pady=(0, 10), padx=30, anchor="w")
        
        if restored_data and restored_data.get("archivos"):
            for a in restored_data["archivos"]: add_file(a)
        else:
            add_file()

        self.nodos.append({
            "tipo_nodo": "concat", "frame": nodo_frame, "salida": entry_salida, 
            "lista_archivos": lista_archivos_entries, "add_file_func": add_file,
            "filtro": filtro_activo, "metodo": metodo_activo, "btn_del": btn_eliminar, 
            "lbl_drag": lbl_drag, "lbl_perfil": lbl_perfil, "lbl_tipo": lbl_tipo
        })
        self.after(50, self.scroll_nodos._parent_canvas.yview_moveto, 1.0)

    def agregar_nodo_puente(self, event=None, restored_data=None):
        c = self.colores
        nodo_frame = ctk.CTkFrame(self.scroll_nodos, fg_color=c["bg"], border_width=1, border_color=c["accent_sec"], corner_radius=6)
        nodo_frame.pack(pady=6, fill="x", padx=5)

        row1 = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        row1.pack(fill="x", padx=10, pady=(10, 5))
        
        lbl_drag = ctk.CTkLabel(row1, text="⣿", cursor="fleur", text_color=c["accent_sec"], font=("Arial", 16))
        lbl_drag.pack(side="left", padx=(0, 5))
        lbl_drag.bind("<ButtonPress-1>", lambda e, f=nodo_frame, lbl=lbl_drag: self._iniciar_arrastre(e, f, lbl))
        lbl_drag.bind("<B1-Motion>", self._arrastrando)
        lbl_drag.bind("<ButtonRelease-1>", self._soltar_arrastre)
        
        lbl_tipo = ctk.CTkLabel(row1, text="🌉 PUENTE", font=("Consolas", 11, "bold"), text_color=c["accent_main"], width=85, anchor="w")
        lbl_tipo.pack(side="left", padx=(0, 5))

        ctk.CTkLabel(row1, text="Salida:", font=("Consolas", 10, "bold"), text_color=c["accent_main"]).pack(side="left", padx=(5, 2))
        entry_salida = ctk.CTkEntry(row1, width=200, placeholder_text="ej: puente_final", fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
        entry_salida.pack(side="left", fill="x", expand=True)

        if restored_data:
            filtro_activo = restored_data.get("filtro", "Unir")
            metodo_activo = restored_data.get("metodo", self.var_metodo.get() if self.var_filtro.get() == "Unir" else "Unir_Lossless")
            entry_salida.insert(0, restored_data.get("salida", ""))
        else:
            filtro_activo = "Unir"
            metodo_activo = self.var_metodo.get() if self.var_filtro.get() == "Unir" else "Unir_Lossless"
            if self.base_name_original:
                sufijo = len([n for n in self.nodos if n["tipo_nodo"] == "puente"]) + 1
                entry_salida.insert(0, f"{self.base_name_original}_puente_{sufijo}")

        lbl_perfil = ctk.CTkLabel(row1, text=f"[{filtro_activo}:{metodo_activo}]", font=("Consolas", 10, "bold"), text_color=c["accent_warn"])
        lbl_perfil.pack(side="right", padx=10)

        btn_eliminar = ctk.CTkButton(row1, text="X", width=28, height=26, fg_color=c["danger"], hover_color="#A00020", font=("Arial", 11, "bold"))
        btn_eliminar.configure(command=lambda f=nodo_frame: self.eliminar_nodo(f))
        btn_eliminar.pack(side="right", padx=(5,0))

        row2 = ctk.CTkFrame(nodo_frame, fg_color="transparent")
        row2.pack(fill="x", padx=10, pady=(0, 10))

        pares = []
        for i in range(1, 5):
            f_par = ctk.CTkFrame(row2, fg_color="transparent")
            f_par.pack(side="left", expand=True, padx=2)
            
            ctk.CTkLabel(f_par, text=f"T{i} Ini:", font=("Consolas", 10, "bold"), text_color=c["accent_warn"]).pack(side="left")
            e_in = ctk.CTkEntry(f_par, width=65, placeholder_text="00:00:00", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
            e_in.pack(side="left", padx=2)
            e_in.bind("<FocusOut>", lambda e, w=e_in: self.auto_formatear_al_desenfocar(w))
            
            ctk.CTkLabel(f_par, text="Fin:", font=("Consolas", 10, "bold"), text_color=c["accent_warn"]).pack(side="left")
            e_out = ctk.CTkEntry(f_par, width=65, placeholder_text="00:00:00", fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
            e_out.pack(side="left", padx=2)
            e_out.bind("<FocusOut>", lambda e, w=e_out: self.auto_formatear_al_desenfocar(w))
            
            if restored_data and "pares" in restored_data and i-1 < len(restored_data["pares"]):
                e_in.insert(0, restored_data["pares"][i-1].get("in", ""))
                e_out.insert(0, restored_data["pares"][i-1].get("out", ""))
            
            pares.append({"in": e_in, "out": e_out})

        self.nodos.append({
            "tipo_nodo": "puente", "frame": nodo_frame, "salida": entry_salida, "pares": pares, 
            "btn_del": btn_eliminar, "lbl_drag": lbl_drag, "filtro": filtro_activo, 
            "metodo": metodo_activo, "lbl_perfil": lbl_perfil, "lbl_tipo": lbl_tipo
        })
        self.after(50, self.scroll_nodos._parent_canvas.yview_moveto, 1.0)

    def eliminar_nodo(self, frame):
        frame.destroy()
        self.nodos = [n for n in self.nodos if n["frame"] != frame]

    # --- VENTANA DE CONSOLA EXTERNA (NATIVA CON OVERLAYS) ---
    def crear_ventana_consola(self):
        self.consola_window = ctk.CTkToplevel(self)
        self.consola_window.title("Consola de Comandos")
        self.consola_normal_geo = "700x400"
        self.consola_window.geometry(self.consola_normal_geo)
        self.consola_window.withdraw()
        self.consola_collapsed = False
        self.consola_window.protocol("WM_DELETE_WINDOW", self.consola_window.withdraw)

        self.frame_consola_main = ctk.CTkFrame(self.consola_window, fg_color="transparent")
        self.frame_consola_main.pack(fill="both", expand=True, padx=5, pady=5)

        self.consola = ctk.CTkTextbox(self.frame_consola_main, state="disabled", font=("Consolas", 11), border_width=1)
        self.consola.pack(fill="both", expand=True)

        self.frame_overlay_top = ctk.CTkFrame(self.consola, fg_color="transparent")
        self.frame_overlay_top.place(relx=1.0, rely=0.0, anchor="ne", x=-15, y=10)

        self.btn_minimize_custom = ctk.CTkButton(self.frame_overlay_top, text="—", width=30, height=24, command=self.toggle_minimize_consola)
        self.btn_minimize_custom.pack(side="left", padx=(0, 5))

        self.var_fijar = ctk.BooleanVar(value=False)
        self.chk_fijar = ctk.CTkCheckBox(self.frame_overlay_top, text="📌 Fijar", variable=self.var_fijar, command=self.toggle_fijar_consola, font=("Arial", 11, "bold"), width=60, checkbox_width=18, checkbox_height=18)
        self.chk_fijar.pack(side="left")
        
        self.btn_cancelar_proceso = ctk.CTkButton(self.frame_overlay_top, text="✖ Cancelar", width=60, height=24, fg_color=self.colores["danger"], hover_color="#A00020", font=("Arial", 11, "bold"), command=self.cancelar_proceso)
        self.btn_cancelar_proceso.pack(side="left", padx=(10, 5))

        self.lbl_progreso_indiv = ctk.CTkLabel(self.consola, text="", font=("Consolas", 12))
        self.lbl_progreso_indiv.place(relx=1.0, rely=1.0, anchor="se", x=-15, y=-45)

        self.lbl_progreso_total = ctk.CTkLabel(self.consola, text="Global: 0.0%", font=("Consolas", 16, "bold"))
        self.lbl_progreso_total.place(relx=1.0, rely=1.0, anchor="se", x=-15, y=-15)

        self.mini_frame = ctk.CTkFrame(self.consola_window, corner_radius=8)
        self.lbl_mini_progreso = ctk.CTkLabel(self.mini_frame, text="0.0%", font=("Consolas", 18, "bold"), cursor="hand2")
        self.lbl_mini_progreso.pack(side="left", padx=10, expand=True)
        self.lbl_mini_progreso.bind("<Button-1>", lambda e: self.toggle_minimize_consola())
        
        self.btn_close_mini = ctk.CTkButton(self.mini_frame, text="✖", width=25, height=25, fg_color="transparent", command=self.consola_window.withdraw)
        self.btn_close_mini.pack(side="right", padx=(0, 5))

    def toggle_fijar_consola(self):
        self.consola_window.attributes("-topmost", self.var_fijar.get())

    def toggle_minimize_consola(self):
        if not self.consola_collapsed:
            if self.var_fijar.get():
                self.consola_normal_geo = self.consola_window.geometry()
                self.frame_consola_main.pack_forget()
                self.lbl_progreso_indiv.place_forget()
                self.lbl_progreso_total.place_forget()
                self.mini_frame.pack(fill="both", expand=True, padx=5, pady=5)
                self.consola_window.geometry("200x80")
                self.consola_collapsed = True
            else:
                self.consola_window.iconify()
        else:
            self.mini_frame.pack_forget()
            self.frame_consola_main.pack(fill="both", expand=True, padx=5, pady=5)
            self.lbl_progreso_indiv.place(relx=1.0, rely=1.0, anchor="se", x=-15, y=-45)
            self.lbl_progreso_total.place(relx=1.0, rely=1.0, anchor="se", x=-15, y=-15)
            self.consola_window.geometry(getattr(self, 'consola_normal_geo', "700x400"))
            self.consola_collapsed = False
            
    def cancelar_proceso(self):
        if messagebox.askyesno("Cancelar", "¿Estás seguro de que deseas abortar el renderizado en curso?"):
            self.cancel_requested = True
            if hasattr(self, 'current_process') and self.current_process:
                try:
                    self.current_process.kill()
                except Exception:
                    pass
            self.log_consola("\n[!] SOLICITUD DE CANCELACIÓN RECIBIDA. ABORTANDO...")

    # --- VENTANA EXCLUSIVA PARA HERRAMIENTA JPG (NATIVA) ---
    def crear_ventana_jpg(self):
        self.jpg_window = ctk.CTkToplevel(self)
        self.jpg_window.title("Estudio de Capturas JPG")
        self.jpg_window.geometry("800x650")
        self.jpg_window.minsize(360, 400)
        self.jpg_window.withdraw()
        self.jpg_window.protocol("WM_DELETE_WINDOW", self.jpg_window.withdraw)

        self.frame_cuerpo_jpg = ctk.CTkFrame(self.jpg_window, fg_color="transparent")
        self.frame_cuerpo_jpg.pack(fill="both", expand=True, padx=10, pady=10)

        self.var_fijar_jpg = ctk.BooleanVar(value=False)
        self.chk_fijar_jpg = ctk.CTkCheckBox(self.frame_cuerpo_jpg, text="📌 Fijar", variable=self.var_fijar_jpg, command=lambda: self.jpg_window.attributes("-topmost", self.var_fijar_jpg.get()), font=("Arial", 11, "bold"), width=60, checkbox_width=18, checkbox_height=18)
        self.chk_fijar_jpg.pack(anchor="ne", pady=(0, 5))

        frame_controles = ctk.CTkFrame(self.frame_cuerpo_jpg, fg_color="transparent")
        frame_controles.pack(fill="x", pady=(0, 5))
        
        self.lbl_tiempo_jpg = ctk.CTkLabel(frame_controles, text="TIEMPO (Enter ⮐):", font=("Consolas", 14, "bold"))
        self.lbl_tiempo_jpg.pack(side="left", padx=(0, 5))

        self.entry_jpg_tiempo = ctk.CTkEntry(frame_controles, width=140, justify="center", font=("Consolas", 16, "bold"))
        self.entry_jpg_tiempo.pack(side="left")
        self.entry_jpg_tiempo.bind("<Return>", self.generar_preview_jpg)
        self.entry_jpg_tiempo.bind("<FocusOut>", lambda e, w=self.entry_jpg_tiempo: self.auto_formatear_al_desenfocar(w))

        self.lbl_progreso_jpg = ctk.CTkLabel(frame_controles, text="0.0%", font=("Consolas", 14, "bold"))
        self.lbl_progreso_jpg.pack(side="left", padx=(15, 0))

        frame_opciones_jpg = ctk.CTkFrame(self.frame_cuerpo_jpg, fg_color="transparent")
        frame_opciones_jpg.pack(fill="x", pady=(0, 10))

        f_none = ctk.CTkFrame(frame_opciones_jpg, fg_color="transparent")
        f_none.pack(side="left", padx=(0, 15))
        ctk.CTkCheckBox(f_none, text="Ninguna", variable=self.var_jpg_none, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18, command=self.toggle_jpg_none).pack(side="left")
        
        f_png = ctk.CTkFrame(frame_opciones_jpg, fg_color="transparent")
        f_png.pack(side="left", padx=(0, 15))
        ctk.CTkCheckBox(f_png, text="Formato PNG", variable=self.var_jpg_png, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18, command=self.toggle_jpg_other).pack(side="left")
        
        f_4k = ctk.CTkFrame(frame_opciones_jpg, fg_color="transparent")
        f_4k.pack(side="left", padx=(0, 15))
        ctk.CTkCheckBox(f_4k, text="Escalar a 4K", variable=self.var_jpg_4k, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18, command=self.toggle_jpg_other).pack(side="left")
        
        f_sharp = ctk.CTkFrame(frame_opciones_jpg, fg_color="transparent")
        f_sharp.pack(side="left", padx=(0, 15))
        ctk.CTkCheckBox(f_sharp, text="Nitidez+", variable=self.var_jpg_sharp, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18, command=self.toggle_jpg_other).pack(side="left")
        
        f_ext = ctk.CTkFrame(frame_opciones_jpg, fg_color="transparent")
        f_ext.pack(side="left", padx=(0, 15))
        ctk.CTkCheckBox(f_ext, text="Calidad Extrema", variable=self.var_jpg_extreme, font=("Arial", 11, "bold"), checkbox_width=18, checkbox_height=18, command=self.toggle_jpg_other).pack(side="left")

        self.frame_preview_jpg = ctk.CTkFrame(self.frame_cuerpo_jpg, corner_radius=8)
        self.frame_preview_jpg.pack(fill="both", expand=True, pady=(0, 10))
        
        self.canvas_preview_jpg = tk.Canvas(self.frame_preview_jpg, highlightthickness=0)
        self.canvas_preview_jpg.pack(fill="both", expand=True, pady=10, padx=10)
        
        self.canvas_preview_jpg.bind("<MouseWheel>", self.on_zoom_scroll)
        self.canvas_preview_jpg.bind("<Button-4>", self.on_zoom_scroll)
        self.canvas_preview_jpg.bind("<Button-5>", self.on_zoom_scroll)
        self.canvas_preview_jpg.bind("<ButtonPress-1>", self.on_pan_start)
        self.canvas_preview_jpg.bind("<B1-Motion>", self.on_pan_move)
        
        self.frame_preview_jpg.bind("<Configure>", self.on_resize_jpg_window)

        self.btn_guardar_jpg = ctk.CTkButton(self.frame_cuerpo_jpg, text="💾 GUARDAR CAPTURA EN DISCO", font=("Arial", 14, "bold"), height=40, command=self.guardar_preview_jpg)
        self.btn_guardar_jpg.pack(fill="x", padx=20)

    def set_canvas_text(self, texto, color_key="accent_main"):
        try:
            self.canvas_preview_jpg.delete("all")
            w = self.canvas_preview_jpg.winfo_width()
            h = self.canvas_preview_jpg.winfo_height()
            if w < 10: w = 780
            if h < 10: h = 400
            
            c = self.colores.get(color_key, self.colores["accent_main"])
            self.canvas_preview_jpg.create_text(w/2, h/2, text=texto, fill=c, font=("Consolas", 13, "bold"), justify="center", width=w-20)
        except Exception:
            pass

    def reset_zoom_pan(self):
        self.jpg_zoom = 1.0
        self.jpg_pan_x = 0
        self.jpg_pan_y = 0

    def on_zoom_scroll(self, event):
        if not self.raw_jpg_image: return
        
        zoom_delta = 1.0
        if hasattr(event, 'delta') and event.delta:
            if event.delta > 0: zoom_delta = 1.15
            else: zoom_delta = 1 / 1.15
        elif hasattr(event, 'num'):
            if event.num == 4: zoom_delta = 1.15
            elif event.num == 5: zoom_delta = 1 / 1.15
            
        self.jpg_zoom *= zoom_delta
        self.jpg_zoom = max(0.1, min(self.jpg_zoom, 20.0))
        self._aplicar_thumbnail_jpg()

    def on_pan_start(self, event):
        self.drag_start_x = event.x
        self.drag_start_y = event.y

    def on_pan_move(self, event):
        if not self.raw_jpg_image: return
        dx = event.x - self.drag_start_x
        dy = event.y - self.drag_start_y
        
        self.jpg_pan_x += dx
        self.jpg_pan_y += dy
        
        self.drag_start_x = event.x
        self.drag_start_y = event.y
        self._aplicar_thumbnail_jpg()

    def toggle_jpg_none(self):
        if self.var_jpg_none.get():
            self.var_jpg_png.set(False)
            self.var_jpg_4k.set(False)
            self.var_jpg_sharp.set(False)
            self.var_jpg_extreme.set(False)
        else:
            if not any([self.var_jpg_png.get(), self.var_jpg_4k.get(), self.var_jpg_sharp.get(), self.var_jpg_extreme.get()]):
                self.var_jpg_none.set(True)
                return
        self.generar_preview_jpg()

    def toggle_jpg_other(self):
        if any([self.var_jpg_png.get(), self.var_jpg_4k.get(), self.var_jpg_sharp.get(), self.var_jpg_extreme.get()]):
            self.var_jpg_none.set(False)
        else:
            self.var_jpg_none.set(True)
        self.generar_preview_jpg()

    def abrir_ventana_jpg(self):
        if not self.input_file:
            messagebox.showwarning("Faltan datos", "Selecciona primero un video de origen en la Sección 1.")
            return
            
        self.jpg_window.deiconify()
        if not self.var_fijar_jpg.get():
            self.jpg_window.lift()
            
        if not self.entry_jpg_tiempo.get():
            self.entry_jpg_tiempo.insert(0, "00:00:00.30")

    def generar_preview_jpg(self, event=None):
        if not self.input_file:
            return

        tiempo_crudo = self.entry_jpg_tiempo.get()
        tiempo_form = self.formatear_tiempo_str(tiempo_crudo)
        if not tiempo_form: tiempo_form = "00:00:00.30"
        
        self.entry_jpg_tiempo.delete(0, 'end')
        self.entry_jpg_tiempo.insert(0, tiempo_form)

        ext = ".png" if self.var_jpg_png.get() else ".jpg"
        out_path = os.path.join(tempfile.gettempdir(), f"inline_preview_{uuid.uuid4().hex[:6]}{ext}")
        self.temp_img_path = out_path
        
        self.jpg_gen_counter += 1
        current_gen = self.jpg_gen_counter
        
        self.set_canvas_text(f"Generando previsualización en {ext.upper()}...", "accent_main")
        self.lbl_progreso_jpg.configure(text="0.0%")
        
        threading.Thread(target=self._hilo_generar_preview_jpg, args=(tiempo_form, out_path, current_gen), daemon=True).start()

    def _hilo_generar_preview_jpg(self, tiempo, out_path, current_gen):
        try:
            cmd = ["ffmpeg", "-y", "-ss", tiempo, "-i", self.input_file, "-frames:v", "1"]
            
            filtros = []
            if self.var_jpg_4k.get():
                filtros.append("scale=3840:-1:flags=lanczos")
            if self.var_jpg_sharp.get():
                filtros.append("unsharp=5:5:1.0:5:5:0.0")
                
            if filtros:
                cmd.extend(["-vf", ",".join(filtros)])
                
            if not self.var_jpg_png.get():
                q_val = "1" if self.var_jpg_extreme.get() else "2"
                cmd.extend(["-q:v", q_val])
                
            cmd.extend(["-strict", "unofficial", out_path])
            
            resultado = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)

            self.after(0, lambda: self._procesar_resultado_jpg(out_path, current_gen, resultado))
            
        except Exception as e:
            self.after(0, lambda err=str(e): self._error_resultado_jpg(current_gen, err))
            self.mostrar_error_emergente("Error en Captura", f"Falló la extracción de la imagen:\n{str(e)}")

    def _procesar_resultado_jpg(self, out_path, current_gen, resultado):
        if current_gen != self.jpg_gen_counter: return

        if os.path.exists(out_path) and resultado.returncode == 0:
            self.mostrar_preview_jpg(out_path)
            self.lbl_progreso_jpg.configure(text="100.0%")
        else:
            err = resultado.stderr[-150:] if resultado.stderr else "Error desconocido."
            self.set_canvas_text(f"Error FFmpeg:\n{err}", "danger")
            self.lbl_progreso_jpg.configure(text="ERROR")

    def _error_resultado_jpg(self, current_gen, err_msg):
        if current_gen != self.jpg_gen_counter: return
        self.set_canvas_text(f"Error de sistema:\n{err_msg}", "danger")
        self.lbl_progreso_jpg.configure(text="ERROR")

    def mostrar_preview_jpg(self, out_path):
        try:
            with Image.open(out_path) as img:
                self.raw_jpg_image = img.copy()
            self._aplicar_thumbnail_jpg()
        except Exception as e:
            self.set_canvas_text(f"Error cargando imagen:\n{e}", "danger")
            self.mostrar_error_emergente("Error de Imagen", f"No se pudo cargar la imagen extraída:\n{str(e)}")

    def on_resize_jpg_window(self, event):
        if self.raw_jpg_image:
            if self.jpg_resize_timer:
                self.after_cancel(self.jpg_resize_timer)
            self.jpg_resize_timer = self.after(200, self._aplicar_thumbnail_jpg)

    def _aplicar_thumbnail_jpg(self):
        if not self.raw_jpg_image: return
        try:
            self.frame_preview_jpg.update_idletasks()
            img_copy = self.raw_jpg_image.copy()
            
            canvas_w = self.canvas_preview_jpg.winfo_width()
            canvas_h = self.canvas_preview_jpg.winfo_height()
            
            if canvas_w < 10: canvas_w = 800
            if canvas_h < 10: canvas_h = 400
            
            scale_w = canvas_w / img_copy.width
            scale_h = canvas_h / img_copy.height
            base_scale = min(scale_w, scale_h)
            
            final_scale = base_scale * self.jpg_zoom
            
            new_w = max(1, int(img_copy.width * final_scale))
            new_h = max(1, int(img_copy.height * final_scale))
            
            if new_w > 12000 or new_h > 12000: return 
            
            img_resized = img_copy.resize((new_w, new_h), Image.LANCZOS)
            self.current_preview_image = ImageTk.PhotoImage(img_resized)
            
            center_x = (canvas_w / 2) + self.jpg_pan_x
            center_y = (canvas_h / 2) + self.jpg_pan_y
            
            self.canvas_preview_jpg.delete("all")
            self.canvas_preview_jpg.create_image(center_x, center_y, image=self.current_preview_image, anchor="center")
            
        except Exception as e:
            print(f"Advertencia Canvas: {e}")

    def guardar_preview_jpg(self):
        if not getattr(self, 'temp_img_path', None) or not os.path.exists(self.temp_img_path):
            return
            
        tiempo_txt = self.entry_jpg_tiempo.get().replace(":", "-").replace(".", "-")
        base = self.base_name_original if self.base_name_original else "video"
        ext = os.path.splitext(self.temp_img_path)[1]
        default_name = f"{base}_cap_{tiempo_txt}{ext}"
        ruta_salida = os.path.join(self.output_dir, default_name)
        
        # Nueva validación de existencia para JPG
        if os.path.exists(ruta_salida):
            if not messagebox.askyesno("Sobrescribir", f"El archivo de imagen '{default_name}' ya existe.\n\n¿Deseas sobrescribirlo?"):
                return
        
        try:
            shutil.copy(self.temp_img_path, ruta_salida)
            messagebox.showinfo("Guardado", f"Imagen guardada exitosamente en:\n{ruta_salida}")
        except Exception as e:
            self.mostrar_error_emergente("Error al Guardar", f"No se pudo guardar la imagen:\n{str(e)}")

    def formatear_tiempo_str(self, t_str):
        if not t_str.strip(): return ""
        try:
            if '.' in t_str:
                time_part, ms_part = t_str.split('.', 1)
                ms_part = "." + ms_part
            else:
                time_part = t_str
                ms_part = ""

            parts = time_part.split(':')
            if len(parts) == 1:
                s = int(parts[0])
                m = s // 60
                s = s % 60
                h = m // 60
                m = m % 60
            elif len(parts) == 2:
                m = int(parts[0])
                s = int(parts[1])
                m += s // 60
                s = s % 60
                h = m // 60
                m = m % 60
            elif len(parts) == 3:
                h = int(parts[0])
                m = int(parts[1])
                s = int(parts[2])
            else:
                return t_str 

            return f"{h:02d}:{m:02d}:{s:02d}{ms_part}"
        except Exception:
            return t_str 
            
    def auto_formatear_al_desenfocar(self, entry_widget):
        val = entry_widget.get().strip()
        if val:
            formato = self.formatear_tiempo_str(val)
            if formato != val:
                entry_widget.delete(0, 'end')
                entry_widget.insert(0, formato)

    def parse_time_to_seconds(self, t_str):
        try:
            parts = str(t_str).strip().split(':')
            if len(parts) == 3:
                return float(parts[0]) * 3600 + float(parts[1]) * 60 + float(parts[2])
            elif len(parts) == 2:
                return float(parts[0]) * 60 + float(parts[1])
            elif len(parts) == 1:
                return float(parts[0])
        except ValueError:
            pass
        return 0.0

    def seleccionar_archivo(self):
        ruta = filedialog.askopenfilename(title="Seleccionar Video", filetypes=[("Archivos de Video", "*.mp4 *.avi *.mkv *.mov"), ("Todos los archivos", "*.*")])
        if ruta:
            self.cargar_archivo_unico(ruta)

    def cargar_archivo_unico(self, ruta):
        self.input_file = ruta
        self.output_dir = os.path.dirname(ruta)
        filename = os.path.basename(ruta)
        self.base_name_original = os.path.splitext(filename)[0] 

        self.entry_input.delete(0, 'end')
        self.entry_input.insert(0, self.input_file)
        
        self.actualizar_info_video()

    def on_drop(self, event):
        archivos_sucios = self.tk.splitlist(event.data)
        validos = [f for f in archivos_sucios if f.lower().endswith(('.mp4', '.avi', '.mkv', '.mov', '.wmv', '.flv', '.webm', '.m4v'))]
        
        if not validos:
            messagebox.showwarning("Formato Inválido", "Por favor arrastra archivos de video válidos.")
            return

        filtro = self.var_filtro.get()
        alcance_normal = self.var_alcance.get()
        alcance_unir = self.var_alcance_unir.get()
        
        if filtro == "Unir":
            if alcance_unir == "Concatenar":
                self.agregar_nodo_concat(restored_data={"archivos": validos})
            else:
                if len(validos) > 1:
                    messagebox.showwarning("Modo Puente", "Solo se acepta UN archivo base para crear un puente.\nSe ignorarán los demás.")
                self.cargar_archivo_unico(validos[0])
                self.agregar_nodo_puente()
        else:
            if alcance_normal == "Cortes":
                if len(validos) > 1:
                    messagebox.showwarning("Modo Cortes", "Solo se acepta UN archivo base para el modo de Cortes.\nSe ignorarán los demás.")
                self.cargar_archivo_unico(validos[0])
                self.agregar_nodo_corte()
            else:
                # Nuevo: Crea un Nodo Completo e inserta todos los videos arrastrados en su interior
                archivos_data = [{"input": f, "salida": f"{os.path.splitext(os.path.basename(f))[0]}_procesado"} for f in validos]
                self.agregar_nodo_completo(restored_data={"archivos": archivos_data})

    def actualizar_info_video(self):
        ruta = self.input_file
        if not ruta:
            self.lbl_info_video.configure(text=">> NINGÚN ARCHIVO SELECCIONADO.", text_color=self.colores["danger"])
            return

        self.lbl_info_video.configure(text=">> ESCANEANDO METADATOS...", text_color=self.colores["accent_warn"])
        self.update()

        try:
            size_bytes = os.path.getsize(ruta)
            size_mb = size_bytes / (1024 * 1024)
            nombre = os.path.basename(ruta)
            tipo = os.path.splitext(ruta)[1].upper() or "DESCONOCIDO"

            info_str = f"📁 NOMBRE: {nombre}  |  🗂 TIPO: {tipo}  |  💾 TAMAÑO: {size_mb:.2f} MB"

            try:
                cmd = ["ffprobe", "-v", "quiet", "-print_format", "json", "-show_format", "-show_streams", ruta]
                result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
                
                if result.returncode == 0:
                    data = json.loads(result.stdout)
                    width, height = 0, 0
                    for stream in data.get('streams', []):
                        if stream.get('codec_type') == 'video':
                            width = stream.get('width', 0)
                            height = stream.get('height', 0)
                            break
                    duration_sec = float(data.get('format', {}).get('duration', 0))
                    self.duracion_total_segundos = duration_sec
                    
                    m, s = divmod(int(duration_sec), 60)
                    h, m = divmod(m, 60)
                    duracion_str = f"{h:02d}:{m:02d}:{s:02d}"

                    info_str += f"\n📐 RESOLUCIÓN: {width}x{height}  |  ⏱ DURACIÓN: {duracion_str}"
                else:
                    info_str += "\n⚠ ERROR AL EXTRAER RESOLUCIÓN/DURACIÓN."
            except FileNotFoundError:
                info_str += "\n⚠ (Requiere 'ffprobe' en sistema para datos extra)"
            except Exception as e:
                info_str += f"\n⚠ Error FFprobe: {str(e)}"

            self.lbl_info_video.configure(text=info_str, text_color=self.colores["accent_main"])
        except Exception as e:
            self.lbl_info_video.configure(text=f"📁 NOMBRE: {os.path.basename(ruta)}\n⚠ ERROR DE LECTURA: {str(e)}", text_color=self.colores["danger"])

    def log_consola(self, mensaje):
        def _update_log():
            self.consola.configure(state="normal")
            self.consola.insert("end", mensaje + "\n")
            self.consola.see("end")
            self.consola.configure(state="disabled")
        self.after(0, _update_log)

    def actualizar_porcentaje_ui(self, porc_gral_str, porc_indiv_str="", idx=0, total=0): #Porcentaje
        self.lbl_progreso_total.configure(text=f"Global: {porc_gral_str}")
        
        if hasattr(self, 'lbl_progreso_indiv') and self.lbl_progreso_indiv.winfo_exists():
            if porc_indiv_str:
                self.lbl_progreso_indiv.configure(text=f"Índice i={idx}/{total} : {porc_indiv_str}")
            else:
                self.lbl_progreso_indiv.configure(text="")
                
        # ACTUALIZAR EL PORCENTAJE EN LA UI PRINCIPAL TAMBIÉN
        if hasattr(self, 'lbl_progreso_mini') and self.lbl_progreso_mini.winfo_exists():
            self.lbl_progreso_mini.configure(text=f"Global: {porc_gral_str}")
        if hasattr(self, 'lbl_mini_progreso') and self.lbl_mini_progreso.winfo_exists():
            self.lbl_mini_progreso.configure(text=porc_gral_str)

    def reiniciar_interfaz(self):
        self.input_file = ""
        self.output_dir = ""
        self.base_name_original = ""
        self.duracion_total_segundos = 0.0
        
        self.entry_input.delete(0, 'end')
        self.lbl_info_video.configure(text=">> ESPERANDO SEÑAL DE VIDEO...", text_color=self.colores["accent_sec"])
        self.consola.configure(state="normal")
        self.consola.delete("0.0", "end")
        self.consola.configure(state="disabled")
        
        self.actualizar_porcentaje_ui("0.0%")
        if hasattr(self, 'lbl_progreso_jpg') and self.lbl_progreso_jpg.winfo_exists():
            self.lbl_progreso_jpg.configure(text="0.0%")
        self.consola_window.withdraw()
        self.jpg_window.withdraw()
        
        self.reset_zoom_pan()
        self.raw_jpg_image = None
        self.canvas_preview_jpg.delete("all")
        
        for n in self.nodos:
            n["frame"].destroy()
        self.nodos.clear()

        # REEMPLAZO: Al presionar Reset, recuerda el filtro en el que estabas
        filtro_actual = self.var_filtro.get()
        self.al_cambiar_filtro(filtro_actual)

    def cambiar_tema(self, nombre_tema):
        self.colores = TEMAS[nombre_tema]
        c = self.colores

        if not self.lista_fondos:
            self.configure(fg_color=c["bg"])
        else:
            self.configure(fg_color="transparent")
            
        self.frame_top.configure(fg_color=c["panel"])
        self.frame_bottom.configure(fg_color=c["panel"])
        
        self.scroll_nodos.configure(fg_color=c["bg"])
        self.frame_info_video.configure(fg_color=c["bg"], border_color=c["accent_sec"])

        self.lbl_main_title.configure(text_color=c["accent_warn"])
        self.tema_selector.configure(fg_color=c["accent_sec"], button_color=c["accent_main"], button_hover_color=c["accent_sec"], text_color="black" if nombre_tema in ["Cyberpunk", "Ocean", "Normal", "Sunset", "RetroWave"] else "white")
        self.btn_recargar.configure(fg_color=c["accent_sec"], hover_color=c["danger"], text_color="white")

        self.lbl_t1.configure(text_color=c["accent_warn"])
        self.lbl_t2.configure(text_color=c["accent_warn"])
        self.lbl_t3.configure(text_color=c["accent_warn"])

        self.rb_cortes.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color=c["text"])
        self.rb_completo.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color=c["text"])
        
        if hasattr(self, 'rb_unir_concat'):
            self.rb_unir_concat.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color=c["text"])
            self.rb_unir_puente.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color=c["text"])

        self.entry_input.configure(fg_color=c["bg"], border_color=c["accent_main"], text_color=c["accent_main"])
        self.btn_input.configure(fg_color=c["accent_main"], hover_color=c["accent_sec"], text_color="black" if nombre_tema in ["Cyberpunk", "Ocean", "Bosque", "Normal", "RetroWave", "Sunset", "Hacker", "Dracula"] else "white")
        self.btn_herramienta_jpg.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], text_color="white" if nombre_tema not in ["Dracula"] else "black")

        if "ESPERANDO" in self.lbl_info_video.cget("text"):
            self.lbl_info_video.configure(text_color=c["accent_sec"])
        elif "NINGÚN" in self.lbl_info_video.cget("text") or "ERROR" in self.lbl_info_video.cget("text"):
             self.lbl_info_video.configure(text_color=c["danger"])
        else:
             self.lbl_info_video.configure(text_color=c["accent_main"])

        self.btn_add_time.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"])

        for rb, lbl_i in self.radio_frames:
            rb.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"], border_color=c["accent_main"])
            lbl_i.configure(text_color=c["accent_warn"])

        self.btn_procesar.configure(fg_color=c["accent_warn"], border_color=c["accent_sec"], hover_color=c["accent_main"], 
                                    text_color="black" if nombre_tema != "Black" else "white")

        self.lbl_filtro.configure(text_color=c["accent_main"])
        self.filtro_selector.configure(fg_color=c["accent_sec"], button_color=c["accent_main"], button_hover_color=c["accent_sec"], 
                                       text_color="black" if nombre_tema in ["Cyberpunk", "Ocean", "Normal", "Sunset", "RetroWave"] else "white")
        self.lbl_i_filtro.configure(text_color=c["accent_warn"])
        
        self.consola_window.configure(fg_color=c["bg"])
        self.frame_consola_main.configure(fg_color="transparent")
        self.consola.configure(fg_color=c["bg"], text_color=c["accent_main"], border_color=c["accent_main"])
        if hasattr(self, 'lbl_progreso_indiv'):
            self.lbl_progreso_indiv.configure(text_color=c["accent_sec"], bg_color=c["bg"])
        self.lbl_progreso_total.configure(text_color=c["accent_main"], bg_color=c["bg"])
        self.chk_fijar.configure(text_color=c["accent_main"], fg_color=c["accent_sec"], hover_color=c["accent_main"], bg_color=c["bg"])
        self.btn_minimize_custom.configure(text_color="white", fg_color=c["accent_sec"], hover_color=c["accent_main"], bg_color=c["bg"])
        if hasattr(self, 'btn_cancelar_proceso'):
            self.btn_cancelar_proceso.configure(fg_color=c["danger"], hover_color="#A00020")
        
        if hasattr(self, 'mini_frame') and self.mini_frame.winfo_exists():
            self.mini_frame.configure(fg_color=c["panel"], border_color=c["accent_sec"])
            self.lbl_mini_progreso.configure(text_color=c["accent_main"])
            self.btn_close_mini.configure(text_color=c["danger"], hover_color="#A00020")
            
        self.jpg_window.configure(fg_color=c["bg"])
        self.lbl_progreso_jpg.configure(text_color=c["accent_main"])
        self.chk_fijar_jpg.configure(text_color=c["accent_main"], fg_color=c["accent_sec"], hover_color=c["accent_main"])
        self.frame_cuerpo_jpg.configure(fg_color=c["bg"])
        self.lbl_tiempo_jpg.configure(text_color=c["accent_warn"])
        self.entry_jpg_tiempo.configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
        
        self.frame_preview_jpg.configure(fg_color=c["panel"])
        self.canvas_preview_jpg.configure(bg=c["panel"])
        self.btn_guardar_jpg.configure(fg_color=c["accent_warn"], hover_color=c["accent_main"], text_color="black" if nombre_tema not in ["Black", "Dracula"] else "white")
        
        # Colores de la barra de búsqueda
        if hasattr(self, 'frame_busqueda'):
            self.frame_busqueda.configure(fg_color=c["panel"], border_color=c["accent_sec"])
            self.entry_busqueda.configure(fg_color=c["bg"], border_color=c["accent_main"], text_color=c["text"])
            self.lbl_resultados.configure(text_color=c["text"])
            self.btn_busqueda_prev.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"])
            self.btn_busqueda_next.configure(fg_color=c["accent_sec"], hover_color=c["accent_main"])
            self.btn_busqueda_close.configure(hover_color=c["danger"], text_color=c["text"])

        # Colores para todos los Nodos Maestros
        for nodo in self.nodos:
            nodo["frame"].configure(fg_color=c["bg"], border_color=c["accent_sec"])
            if "lbl_drag" in nodo: nodo["lbl_drag"].configure(text_color=c["accent_sec"])
            if "lbl_tipo" in nodo: nodo["lbl_tipo"].configure(text_color=c["accent_main"])
            if "lbl_perfil" in nodo: nodo["lbl_perfil"].configure(text_color=c["accent_warn"])
            if "btn_del" in nodo: nodo["btn_del"].configure(fg_color=c["danger"])

            if nodo["tipo_nodo"] == "corte":
                nodo["inicio"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
                nodo["fin"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
                nodo["salida"].configure(fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
                
            elif nodo["tipo_nodo"] == "completo":
                if "lista_archivos" in nodo:
                    for f_dict in nodo["lista_archivos"]:
                        if "entry_in" in f_dict: f_dict["entry_in"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
                        if "entry_out" in f_dict: f_dict["entry_out"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])

            elif nodo["tipo_nodo"] == "concat":
                nodo["salida"].configure(fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
                if "lista_archivos" in nodo:
                    for f_dict in nodo["lista_archivos"]:
                        if "entry" in f_dict: f_dict["entry"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
                        
            elif nodo["tipo_nodo"] == "puente":
                nodo["salida"].configure(fg_color=c["panel"], border_color=c["accent_main"], text_color=c["text"])
                for par in nodo["pares"]:
                    par["in"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])
                    par["out"].configure(fg_color=c["panel"], border_color=c["accent_sec"], text_color=c["text"])

    def mostrar_dialogo_sobrescritura(self, archivos):
        dialogo = ctk.CTkToplevel(self)
        dialogo.title("Archivos Existentes")
        dialogo.geometry("450x250")
        dialogo.attributes("-topmost", True)
        dialogo.grab_set()
        dialogo.configure(fg_color=self.colores["bg"])

        lbl_titulo = ctk.CTkLabel(dialogo, text="⚠️ Archivos Duplicados Detectados", font=("Consolas", 14, "bold"), text_color=self.colores["accent_warn"])
        lbl_titulo.pack(pady=(20, 10))

        lista_archivos = "\n".join(archivos[:3]) + ("\n..." if len(archivos)>3 else "")
        lbl_lista = ctk.CTkLabel(dialogo, text=f"Los siguientes archivos ya existen:\n{lista_archivos}", font=("Arial", 12), text_color=self.colores["text"], justify="center")
        lbl_lista.pack(pady=10)

        self._eleccion_dialogo = "cancelar"
        def elegir(opcion):
            self._eleccion_dialogo = opcion
            dialogo.destroy()

        btn_frame = ctk.CTkFrame(dialogo, fg_color="transparent")
        btn_frame.pack(pady=(10, 20))

        ctk.CTkButton(btn_frame, text="Sobrescribir", width=100, fg_color=self.colores["danger"], hover_color="#A00020", command=lambda: elegir("sobrescribir")).pack(side="left", padx=10)
        ctk.CTkButton(btn_frame, text="Renombrar", width=100, fg_color=self.colores["accent_sec"], hover_color=self.colores["accent_main"], command=lambda: elegir("renombrar")).pack(side="left", padx=10)
        ctk.CTkButton(btn_frame, text="Cancelar", width=100, fg_color="#555555", hover_color="#333333", command=lambda: elegir("cancelar")).pack(side="left", padx=10)

        self.wait_window(dialogo)
        return self._eleccion_dialogo

    def generar_informe_log(self, tareas):
        if not tareas: return
        
        out_dir = self.output_dir if self.output_dir else ""
        if not out_dir and tareas:
            out_dir = os.path.dirname(tareas[0].get("salida", ""))
            
        base_name = self.base_name_original if self.base_name_original else "Lote_UI"
        log_path = os.path.join(out_dir, f"{base_name}_informe.log")
        
        try:
            with open(log_path, "w", encoding="utf-8") as f:
                f.write("==================================================\n")
                f.write("      REPORTE DE EDICIÓN - FFMPEG PRO (UI)\n")
                f.write("==================================================\n\n")
                
                f.write(f"[*] PERFIL GLOBAL ACTIVO: {self.var_filtro.get().upper()}\n")
                f.write(f"[*] MÉTODO GLOBAL ACTIVO: {self.var_metodo.get().upper()}\n")
                if self.input_file:
                    f.write(f"[*] ORIGEN PRINCIPAL: {self.input_file}\n")
                    f.write(f"[*] TIEMPO TOTAL: (linea editada manualmente)")
                f.write("\n--- DETALLES DE NODOS APILADOS ---\n\n")
                
                for i, t in enumerate(tareas, 1):
                    f.write(f"NODO #{i} [{t.get('tipo', 'N/A').upper()}]\n")
                    
                    if t["tipo"] == "estandar":
                        f.write(f"    - Origen: {t.get('input', 'N/A')}\n")
                        if t.get('inicio') and t.get('fin'):
                            f.write(f"    - Tiempo Inicio: {t.get('inicio')}\n")
                            f.write(f"    - Tiempo Fin:    {t.get('fin')}\n")
                        else:
                            f.write("    - Alcance: Video Completo\n")
                        f.write(f"    - Perfil: {t.get('filtro', 'N/A')} - {t.get('metodo', 'N/A')}\n")
                        f.write(f"    - Salida Generada: {os.path.basename(t.get('salida', ''))}\n")
                        
                    elif t["tipo"] == "concat":
                        f.write(f"    - Perfil: {t.get('filtro', 'N/A')} - {t.get('metodo', 'N/A')}\n")
                        f.write("    - Archivos a Unir (En Orden):\n")
                        for arch in t.get('archivos', []):
                            f.write(f"         > {arch}\n")
                        f.write(f"    - Salida Generada: {os.path.basename(t.get('salida', ''))}\n")
                        
                    elif t["tipo"] == "puente":
                        f.write(f"    - Origen Base: {t.get('input', 'N/A')}\n")
                        f.write(f"    - Perfil: {t.get('filtro', 'N/A')} - {t.get('metodo', 'N/A')}\n")
                        f.write("    - Segmentos del Puente:\n")
                        for seg in t.get('segmentos', []):
                            f.write(f"         > De {seg.get('ini', '')} a {seg.get('fin', '')}\n")
                        f.write(f"    - Salida Generada: {os.path.basename(t.get('salida', ''))}\n")
                        
                    f.write("\n")
                    
                f.write("==================================================\n")
        except Exception as e:
            self.log_consola(f"[!] Aviso: No se pudo generar el archivo informe.log. {str(e)}")


    def iniciar_procesamiento(self):
        # 1. Guardar estado en sesión
        self.guardar_sesion()

        # 2. Verificación de Espacio en Disco antes de iniciar
        out_dir_check = self.output_dir if self.output_dir else os.getcwd()
        try:
            total, used, free = shutil.disk_usage(out_dir_check)
            if free < 5 * 1024**3: # Menos de 5 GB
                if not messagebox.askyesno("Poco espacio en disco", f"Atención: Solo quedan {free / (1024**3):.2f} GB libres en el disco de destino.\n\nEl renderizado podría corromperse o fallar por falta de espacio.\n¿Deseas continuar de todos modos?"):
                    return
        except Exception:
            pass

        tareas_a_procesar = []
        nombres_usados = set() 
        duracion_esperada_total = 0.0

        for index, nodo in enumerate(self.nodos, start=1):
            if nodo["tipo_nodo"] == "corte":
                if not self.input_file:
                    self.mostrar_error_emergente("Faltan Datos", "Hay nodos de Corte activos pero no hay un video de origen en la Sección 1.")
                    return

                inicio_crudo = nodo["inicio"].get().strip()
                fin_crudo = nodo["fin"].get().strip()
                inicio = self.formatear_tiempo_str(inicio_crudo)
                fin = self.formatear_tiempo_str(fin_crudo)
                nombre_salida = nodo["salida"].get().strip()

                if not inicio or not fin or not nombre_salida:
                     self.mostrar_error_emergente("Datos incompletos", f"En el Corte #{index} faltan datos. Completa Inicio, Fin y Nombre de Salida.")
                     return

                nombre_salida_limpio = self.limpiar_nombre_archivo(nombre_salida)
                if not nombre_salida_limpio:
                     self.mostrar_error_emergente("Nombre inválido", f"El nombre de salida del Corte #{index} no es válido.")
                     return

                if nombre_salida_limpio in nombres_usados:
                     self.mostrar_error_emergente("Nombres duplicados", f"El nombre '{nombre_salida_limpio}' se repite en otro nodo. Usa nombres únicos.")
                     return
                nombres_usados.add(nombre_salida_limpio)
                ruta_salida_absoluta = os.path.join(self.output_dir, f"{nombre_salida_limpio}.mp4")

                segundos_inicio = self.parse_time_to_seconds(inicio)
                segundos_fin = self.parse_time_to_seconds(fin)
                if segundos_fin <= segundos_inicio:
                    self.mostrar_error_emergente("Error Matemático", f"En el Corte #{index}, el tiempo Final debe ser mayor que el tiempo de Inicio.")
                    return
                    
                dur_corte = max(segundos_fin - segundos_inicio, 0.1)  
                duracion_esperada_total += dur_corte

                tareas_a_procesar.append({
                    "tipo": "estandar", "inicio": inicio, "fin": fin, 
                    "salida": ruta_salida_absoluta, "input": self.input_file, "duracion": dur_corte,
                    "filtro": nodo.get("filtro", "Normal"), "metodo": nodo.get("metodo", "Normal"), "hd_opts": nodo.get("hd_opts", {})
                })

            elif nodo["tipo_nodo"] == "completo":
                if not nodo.get("lista_archivos"): continue
                
                for sub_i, f_dict in enumerate(nodo["lista_archivos"], start=1):
                    ruta_entrada = f_dict["entry_in"].get().strip()
                    if not ruta_entrada or not os.path.exists(ruta_entrada):
                         self.mostrar_error_emergente("Archivo Inválido", f"En el lote Completo #{index}, archivo #{sub_i}, la ruta de entrada no existe.")
                         return

                    nombre_salida = f_dict["entry_out"].get().strip()
                    if not nombre_salida:
                         self.mostrar_error_emergente("Datos incompletos", f"En el lote Completo #{index}, archivo #{sub_i} falta el nombre de salida.")
                         return

                    nombre_salida_limpio = self.limpiar_nombre_archivo(nombre_salida)
                    if nombre_salida_limpio in nombres_usados:
                        self.mostrar_error_emergente("Nombres duplicados", f"El nombre '{nombre_salida_limpio}' se repite en otro nodo.")
                        return
                    nombres_usados.add(nombre_salida_limpio)

                    dir_name = os.path.dirname(ruta_entrada)
                    ruta_salida_absoluta = os.path.join(self.output_dir if self.output_dir else dir_name, f"{nombre_salida_limpio}.mp4")

                    try:
                        cmd = ["ffprobe", "-v", "quiet", "-print_format", "json", "-show_format", ruta_entrada]
                        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
                        data = json.loads(result.stdout)
                        dur_total = float(data.get('format', {}).get('duration', 100.0))
                    except Exception:
                        dur_total = 100.0

                    duracion_esperada_total += dur_total
                    tareas_a_procesar.append({
                        "tipo": "estandar", "inicio": None, "fin": None, 
                        "salida": ruta_salida_absoluta, "input": ruta_entrada, "duracion": dur_total,
                        "filtro": nodo.get("filtro", "Normal"), "metodo": nodo.get("metodo", "Normal"),
                        "hd_opts": nodo.get("hd_opts", {})
                    })

            elif nodo["tipo_nodo"] == "concat":
                salida_nombre = nodo["salida"].get().strip()
                if not salida_nombre:
                    self.mostrar_error_emergente("Faltan Datos", f"En el nodo de Concatenación #{index} falta el nombre de salida.")
                    return
                
                archivos = []
                for sub_i, f_dict in enumerate(nodo["lista_archivos"], start=1):
                    ruta = f_dict["entry"].get().strip()
                    if not os.path.exists(ruta):
                        self.mostrar_error_emergente("Archivo no encontrado", f"Nodo Concat #{index} (Archivo {sub_i}): No se encuentra '{ruta}'.")
                        return
                    archivos.append(ruta)
                    
                if len(archivos) < 2:
                    self.mostrar_error_emergente("Faltan Datos", f"El nodo de Concatenación #{index} necesita al menos 2 archivos de video en su lista.")
                    return
                
                nombre_salida_limpio = self.limpiar_nombre_archivo(salida_nombre)
                if nombre_salida_limpio in nombres_usados:
                    self.mostrar_error_emergente("Nombres duplicados", f"El nombre '{nombre_salida_limpio}' de Concatenar ya está en uso por otro nodo.")
                    return
                nombres_usados.add(nombre_salida_limpio)
                
                if not nombre_salida_limpio.lower().endswith(".mp4"): nombre_salida_limpio += ".mp4"
                out_dir = self.output_dir if self.output_dir else os.path.dirname(archivos[0])
                ruta_salida_absoluta = os.path.join(out_dir, nombre_salida_limpio)
                
                dur_total = 0.0
                for a in archivos:
                    try:
                        cmd = ["ffprobe", "-v", "quiet", "-print_format", "json", "-show_format", a]
                        res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
                        dur_total += float(json.loads(res.stdout).get('format', {}).get('duration', 0))
                    except: dur_total += 60.0
                duracion_esperada_total += dur_total
                
                tareas_a_procesar.append({
                    "tipo": "concat", "archivos": archivos, "salida": ruta_salida_absoluta, "duracion": dur_total,
                    "filtro": nodo.get("filtro", "Unir"), "metodo": nodo.get("metodo", "Unir_Lossless")
                })

            elif nodo["tipo_nodo"] == "puente":
                if not self.input_file:
                    self.mostrar_error_emergente("Faltan Datos", f"El puente #{index} requiere un video de origen en la Sección 1.")
                    return

                nombre_salida = nodo["salida"].get().strip()
                if not nombre_salida:
                     self.mostrar_error_emergente("Datos incompletos", f"En el Puente #{index} falta el nombre para el video de salida.")
                     return

                nombre_salida_limpio = self.limpiar_nombre_archivo(nombre_salida)
                if nombre_salida_limpio in nombres_usados:
                     self.mostrar_error_emergente("Nombres duplicados", f"El nombre de salida '{nombre_salida_limpio}' se repite en otro nodo.")
                     return
                nombres_usados.add(nombre_salida_limpio)
                
                if not nombre_salida_limpio.lower().endswith(".mp4"): nombre_salida_limpio += ".mp4"
                ruta_salida_absoluta = os.path.join(self.output_dir, nombre_salida_limpio)
                
                segmentos = []
                dur_puente = 0.0
                for par in nodo["pares"]:
                    ini_crudo = par["in"].get().strip()
                    fin_crudo = par["out"].get().strip()
                    if ini_crudo and fin_crudo:
                        ini = self.formatear_tiempo_str(ini_crudo)
                        fin = self.formatear_tiempo_str(fin_crudo)
                        s_in = self.parse_time_to_seconds(ini)
                        s_out = self.parse_time_to_seconds(fin)
                        if s_out > s_in:
                            dur = s_out - s_in
                            segmentos.append({"ini": ini, "fin": fin, "dur": str(dur)})
                            dur_puente += dur
                
                if not segmentos:
                    self.mostrar_error_emergente("Error Matemático", f"En el Puente #{index} no hay segmentos de tiempo válidos. Asegúrate de que el tiempo FINAL sea mayor que el tiempo INICIAL.")
                    return
                
                duracion_esperada_total += dur_puente
                tareas_a_procesar.append({
                    "tipo": "puente", "input": self.input_file, "segmentos": segmentos, 
                    "salida": ruta_salida_absoluta, "duracion": dur_puente,
                    "filtro": nodo.get("filtro", "Unir"), "metodo": nodo.get("metodo", "Unir_Lossless")
                })


        # ==================================
        # VALIDACIÓN FINAL DE NODOS GLOBALES
        # ==================================
        if not tareas_a_procesar:
            self.mostrar_error_emergente("Lista Vacía", "No hay nodos configurados correctamente para procesar.\nAñade cortes, videos a escala o configuraciones de unión válidas.")
            return
            
        archivos_existentes = []
        for t in tareas_a_procesar:
            if os.path.exists(t["salida"]):
                archivos_existentes.append(os.path.basename(t["salida"]))
                
        if archivos_existentes:
            eleccion = self.mostrar_dialogo_sobrescritura(archivos_existentes)
            if eleccion == "cancelar" or not eleccion:
                return
            elif eleccion == "renombrar":
                for t in tareas_a_procesar:
                    original = t["salida"]
                    if os.path.exists(original):
                        base, ext = os.path.splitext(original)
                        contador = 1
                        while os.path.exists(t["salida"]):
                            t["salida"] = f"{base}_auto{contador}{ext}"
                            contador += 1

        if duracion_esperada_total <= 0:
            duracion_esperada_total = 1.0

        self.consola_window.deiconify()
        if not self.var_fijar.get():
            self.consola_window.lift()
            
        if self.consola_collapsed:
            self.toggle_minimize_consola()

        self.actualizar_porcentaje_ui("0.0%")
        self.btn_procesar.configure(state="disabled", text=">> RENDERIZANDO NODOS... <<", fg_color=self.colores["accent_sec"], text_color="white")
        self.consola.configure(state="normal")
        self.consola.delete("0.0", "end")
        self.consola.configure(state="disabled")
        
        # Generar el archivo LOG de la UI justo antes de iniciar
        self.generar_informe_log(tareas_a_procesar)
        
        hilo = threading.Thread(target=self.ejecutar_lote_ffmpeg, args=(tareas_a_procesar, duracion_esperada_total), daemon=True)
        hilo.start()

    def ejecutar_lote_ffmpeg(self, tareas, duracion_total): #Ventana de Comando
        self.cancel_requested = False
        errores = 0
        archivos_creados = []
        archivos_fallidos = []
        duracion_acumulada_previa = 0.0
        
        self.log_consola(f">>> SISTEMA INICIADO: Mapeo de {len(tareas)} nodo(s) <<<\n")

        try:
            for index, tarea in enumerate(tareas, start=1):
                if self.cancel_requested:
                    break
                    
                ruta_salida = tarea["salida"]
                nombre_base_salida = os.path.basename(ruta_salida)

                if os.path.exists(ruta_salida):
                    self.log_consola(f"[*] AVISO: Sobreescribiendo '{nombre_base_salida}'.")

                self.log_consola(f"[+] PROCESANDO NODO [{index}/{len(tareas)}]: '{nombre_base_salida}'")
                comando = ["ffmpeg", "-y"]
                archivos_basura = []
                output_log = []

                # Leer el perfil incrustado exclusivamente en esta tarea (Nodo)
                filtro = tarea.get("filtro", "Ninguno")
                metodo = tarea.get("metodo", "Normal")
                hd_opts = tarea.get("hd_opts", {})

                if tarea["tipo"] == "estandar":
                    inicio = tarea["inicio"]
                    fin = tarea["fin"]
                    input_archivo = tarea["input"]
                    
                    if inicio and fin:
                        if metodo == "Rapido":
                            comando.extend(["-ss", inicio, "-to", fin, "-i", input_archivo])
                        else:
                            comando.extend(["-i", input_archivo, "-ss", inicio, "-to", fin])
                    else:
                        comando.extend(["-i", input_archivo])

                    if filtro == "VR":
                        if metodo == "Meta360":
                            comando.extend(["-c", "copy", "-movflags", "use_metadata_tags", "-metadata:s:v:0", "stereo_mode=mono", "-metadata:s:v:0", "spherical=true"])
                        elif metodo == "SBS":
                            comando.extend(["-c", "copy", "-metadata:s:v:0", "stereo_mode=left_right"])
                        elif metodo == "TopBottom":
                            comando.extend(["-c", "copy", "-metadata:s:v:0", "stereo_mode=top_bottom"])
                        elif metodo == "Conv360":
                            comando.extend(["-vf", "v360=fisheye:equirectangular", "-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "copy"])
                    elif filtro == "Espejo Horizontal":
                        comando.extend(["-vf", "hflip", "-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "copy"])
                    elif filtro == "HD":
                        if metodo in ["Preciso", "HD_Mejoras"]:
                            comando.extend(["-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "aac"])
                            vfs = []
                            if hd_opts.get("deinterlace"): vfs.append("yadif")
                            if hd_opts.get("denoise"): vfs.append("hqdn3d")
                            if hd_opts.get("upscale"): vfs.append("scale=3840:-1:flags=lanczos")
                            if hd_opts.get("unsharp"): vfs.append("unsharp=5:5:1.0:5:5:0.0")
                            if hd_opts.get("color"): vfs.append("eq=saturation=1.2:contrast=1.1")
                            if hd_opts.get("60fps"): vfs.append("minterpolate='fps=60'")
                            
                            if vfs:
                                comando.extend(["-vf", ",".join(vfs)])
                                
                            if hd_opts.get("bitrate"):
                                comando = [c for c in comando if c not in ["-preset", "fast"]]
                                comando.extend(["-preset", "slow"])
                        else:
                            comando.extend(["-c", "copy"])
                    else:
                        if metodo == "Preciso":
                            comando.extend(["-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "copy"])
                        else:
                            comando.extend(["-c", "copy"])

                elif tarea["tipo"] in ["concat", "puente"]:
                    list_path = os.path.join(tempfile.gettempdir(), f"list_{uuid.uuid4().hex}.txt")
                    archivos_basura.append(list_path)
                    
                    archivos_a_unir = []
                    if tarea["tipo"] == "concat":
                        archivos_a_unir = tarea["archivos"]
                    else: 
                        self.log_consola(f"   > Extrayendo {len(tarea['segmentos'])} piezas temporalmente (Precisión exacta)...")
                        for i, seg in enumerate(tarea["segmentos"]):
                            tf = os.path.join(tempfile.gettempdir(), f"seg_{uuid.uuid4().hex}_{i}.mp4")
                            archivos_basura.append(tf)
                            archivos_a_unir.append(tf)
                            cmd_cut = ["ffmpeg", "-y", "-ss", seg["ini"], "-i", tarea["input"], "-t", seg["dur"], "-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "aac", "-avoid_negative_ts", "make_zero", tf]
                            
                            cut_proc = subprocess.run(cmd_cut, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0)
                            if cut_proc.returncode != 0:
                                output_log.extend(cut_proc.stderr.splitlines())

                    with open(list_path, "w", encoding="utf-8") as f:
                        for arch in archivos_a_unir:
                            arch_formatted = arch.replace('\\', '/')
                            f.write(f"file '{arch_formatted}'\n")

                    comando.extend(["-f", "concat", "-safe", "0", "-i", list_path])
                    if metodo == "Unir_Lossless":
                        comando.extend(["-c", "copy"])
                    else: 
                        comando.extend(["-c:v", "libx264", "-crf", "18", "-preset", "fast", "-c:a", "aac"])

                comando.append(ruta_salida)
                self.log_consola(f"   > CMD: {' '.join(comando)}\n")
                
                self.current_process = subprocess.Popen(
                    comando,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    universal_newlines=True,
                    creationflags=subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0
                )

                for linea in self.current_process.stdout:
                    output_log.append(linea.strip())
                    if len(output_log) > 10:
                        output_log.pop(0)
                        
                    if "time=" in linea:
                        try:
                            match = re.search(r"time=\s*(\d+:\d+:\d+\.\d+)", linea)
                            if match:
                                time_part = match.group(1)
                                current_ffmpeg_sec = self.parse_time_to_seconds(time_part)
                                
                                p_indiv = min((current_ffmpeg_sec / tarea["duracion"]) * 100, 100.0) if tarea["duracion"] else 0.0
                                progreso_total_sec = duracion_acumulada_previa + current_ffmpeg_sec
                                p_gral = min((progreso_total_sec / duracion_total) * 100, 100.0)
                                
                                self.after(0, lambda pg=p_gral, pi=p_indiv, i=index, t=len(tareas): self.actualizar_porcentaje_ui(f"{pg:.1f}%", f"{pi:.1f}%", i, t))
                        except Exception as p_err:
                            self.log_consola(f"   [!] Aviso interno: Fallo leve al calcular progreso. ({str(p_err)})")

                self.current_process.wait()
                duracion_acumulada_previa += tarea["duracion"]
                
                for bas in archivos_basura:
                    if os.path.exists(bas):
                        try: os.remove(bas)
                        except: pass

                if self.cancel_requested:
                    break

                if self.current_process.returncode != 0:
                    self.log_consola(f"   [!] ERROR: El comando falló a las {datetime.datetime.now().strftime('%H:%M:%S')}")
                    motivo = "\n       ".join(output_log[-4:]) if output_log else "Revisa la ruta o codec."
                    archivos_fallidos.append((nombre_base_salida, motivo))
                    errores += 1
                    
                    dialog = DialogThreadSafe(self, f"Error en Archivo (i={index}/{len(tareas)})", f"El archivo '{nombre_base_salida}' falló al renderizarse.\n\nMotivo:\n{motivo}\n\n¿Deseas omitir este archivo y SEGUIR con el resto (Sí), o CANCELAR todo el proceso (No)?")
                    respuesta = dialog.show()
                    
                    if not respuesta:
                        self.cancel_requested = True
                        self.log_consola("\n[!] PROCESO CANCELADO POR EL USUARIO TRAS UN ERROR.")
                        break
                    else:
                        self.log_consola("\n[*] OMITIENDO ARCHIVO Y CONTINUANDO...")
                else:
                    self.log_consola(f"   [OK] Completado a las {datetime.datetime.now().strftime('%H:%M:%S')}.")
                    archivos_creados.append(nombre_base_salida)
                    
                self.current_process = None

            if self.cancel_requested:
                 self.log_consola(f"\n[ABORTADO] El usuario detuvo el proceso a las {datetime.datetime.now().strftime('%H:%M:%S')}.")
            elif errores == 0:
                self.after(0, lambda: self.actualizar_porcentaje_ui("100.0%", "100.0%", len(tareas), len(tareas)))
                self.log_consola(f"\n[SUCCESS] Renderizado Multi-Nodos Finalizado con éxito a las {datetime.datetime.now().strftime('%H:%M:%S')}.")
            else:
                self.log_consola(f"\n[WARNING] Sistema finalizado con {errores} error(es) a las {datetime.datetime.now().strftime('%H:%M:%S')}.")
                self.log_consola("\n--- 🛑 REPORTE DE ERRORES ---")
                for arch, mot in archivos_fallidos:
                    self.log_consola(f"❌ {arch}:\n       {mot}")

        except Exception as e:
            error_string = "".join(traceback.format_exception(type(e), e, e.__traceback__))
            self.log_consola(f"\n[ERROR FATAL] Excepción en hilo principal de renderizado:\n{error_string}")
            self.mostrar_error_emergente("Fallo Crítico del Sistema", f"El proceso se interrumpió inesperadamente.\n\nError:\n{str(e)}")
            
        finally:
            def _restaurar_boton():
                self.btn_procesar.configure(state="normal", text=">> RENDERIZAR <<", 
                                            fg_color=self.colores["accent_warn"], text_color="black" if self.tema_selector.get() not in ["Black", "Dracula"] else "white")
            self.after(0, _restaurar_boton)

def manejador_excepciones_global(exc_type, exc_value, exc_traceback):
    """Atrapa absolutamente cualquier error no controlado y lo muestra en una ventana en lugar de crashear en silencio."""
    error_msg = "".join(traceback.format_exception(exc_type, exc_value, exc_traceback))
    print(error_msg) # Se sigue imprimiendo por seguridad
    
    # Crear una ventana tk temporal si la app principal ya colapsó
    root = tk.Tk()
    root.withdraw()
    messagebox.showerror("Error Inesperado del Sistema", f"Se ha detectado un fallo interno. Por favor reporta esto:\n\n{exc_value}", parent=root)
    root.destroy()

sys.excepthook = manejador_excepciones_global

if __name__ == "__main__":
    app = FFmpegEditorPro()
    app.mainloop()
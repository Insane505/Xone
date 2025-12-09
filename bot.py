import tkinter as tk
from tkinter import scrolledtext, messagebox, filedialog, simpledialog
import google.generativeai as genai
import chromadb
import os
import threading
import shutil
import re
import json
import uuid
import time
from tkinter import Canvas 
from functools import partial

# --- КОНФИГУРАЦИЯ ---
# !!! Замените на ваш реальный ключ !!!
API_KEY = "AIzaSyBEKAZfXtzg1jShICTgOZ8q333d87XFZes".strip() 

# Папки и файлы
KNOWLEDGE_FOLDER = "knowledge_base"
DB_FOLDER = "chroma_db_store"
HISTORY_FILE = "sessions_history.json" 

# Параметры RAG
CHUNK_SIZE = 1000
CHUNK_OVERLAP = 200

# --- ЦВЕТА (Минималистичный Графит/Синий Акцент) ---
COLORS = {
    "bg_main": "#1E1E1E",          
    "bg_sidebar": "#282828",       
    "accent_primary": "#4A90E2",   # Основной синий акцент
    "accent_hover": "#3D7FD4",     
    "text_white": "#F0F0F0",       
    "text_gray": "#A0A0A0",        
    "chat_user": "#33414F",        
    "chat_bot": "#282828",         
    "input_bg": "#2D2D2D",         
    "list_select": "#3A3A3A",
    "border_color": "#444444"      
}

# Шрифты
FONT_FAMILY = "Segoe UI"
FONT_TITLE = (FONT_FAMILY, 15, "bold")
FONT_MAIN = (FONT_FAMILY, 11)
FONT_BUTTON = (FONT_FAMILY, 9, "bold")
FONT_INPUT = (FONT_FAMILY, 12)
FONT_ROLE_TAG = (FONT_FAMILY, 9, "bold") 

# Радиус для закругленных углов
CORNER_RADIUS = 8 

# --- ЦВЕТА РАДУГИ ДЛЯ ЗАГОЛОВКА (Матовые) ---
RAINBOW_COLORS = [
    "#FF6666", "#FFD700", "#90EE90", "#ADD8E6", "#C0C0FF", "#E0B0FF"
]

# --- ТРИГГЕРЫ ДЛЯ ПРОАКТИВНОГО ПОВЕДЕНИЯ ---
GREETING_TRIGGERS = ['привет', 'здравствуйте', 'приветствую', 'хай', 'hello', 'hi', 'начать']


# --- КЛАСС ЗАКРУГЛЕННОЙ КНОПКИ (Использование Canvas) ---
class RoundButton(tk.Frame):
    def __init__(self, parent, width, height, corner_radius, padding, bg, fg, text, command, font, *args, **kwargs):
        
        self.hover_color = kwargs.pop("activebackground", bg)
        
        # 1. Вызываем конструктор Frame, передавая фон родителя
        tk.Frame.__init__(self, parent, bg=parent['bg'], *args, **kwargs)
        
        self.command = command
        self.bg = bg
        self.fg = fg
        self.original_bg = bg
        self.corner_radius = corner_radius
        self.padding = padding
        
        # 2. Создаем Canvas
        self.canvas = tk.Canvas(self, borderwidth=0, highlightthickness=0, bg=parent['bg'])
        
        # Размеры для Canvas
        canvas_w = width + 2 * padding
        canvas_h = height + 2 * padding
        self.canvas.config(width=canvas_w, height=canvas_h)
        self.canvas.pack(padx=0, pady=0)
        
        # Рисуем закругленный прямоугольник
        self.round_rect = self.draw_rounded_rectangle(padding, padding, width + padding, height + padding, corner_radius, fill=self.bg)
        
        # Добавляем текст (Центрирование)
        self.text = self.canvas.create_text(
            canvas_w / 2, canvas_h / 2, text=text, fill=self.fg, font=font
        )

        # Привязываем события
        self.canvas.tag_bind(self.round_rect, "<Button-1>", self._on_click)
        self.canvas.tag_bind(self.text, "<Button-1>", self._on_click)
        self.canvas.bind("<Enter>", self._on_enter)
        self.canvas.bind("<Leave>", self._on_leave)
        
        self.canvas.config(cursor="hand2")

    def draw_rounded_rectangle(self, x1, y1, x2, y2, radius, **kwargs):
        points = [x1+radius, y1, 
                  x2-radius, y1, 
                  x2, y1, 
                  x2, y1+radius, 
                  x2, y2-radius, 
                  x2, y2, 
                  x2-radius, y2, 
                  x1+radius, y2, 
                  x1, y2, 
                  x1, y2-radius, 
                  x1, y1+radius, 
                  x1, y1]
        return self.canvas.create_polygon(points, **kwargs, smooth=True)

    def _on_click(self, event):
        if self.command:
            self.command()

    def _on_enter(self, event):
        self.canvas.itemconfig(self.round_rect, fill=self.hover_color)

    def _on_leave(self, event):
        self.canvas.itemconfig(self.round_rect, fill=self.original_bg)
        
    def config(self, state=None, text=None, bg=None, activebackground=None):
        if state:
            cursor = "arrow" if state == "disabled" else "hand2"
            if hasattr(self, 'canvas'): 
                self.canvas.config(cursor=cursor)
            
            if state == "disabled":
                if hasattr(self, 'round_rect'):
                    self.canvas.itemconfig(self.round_rect, fill="#404040")
                self.original_bg = "#404040"
            elif bg and hasattr(self, 'round_rect'):
                self.canvas.itemconfig(self.round_rect, fill=bg)
                self.original_bg = bg

        if text:
            if hasattr(self, 'text'):
                self.canvas.itemconfig(self.text, text=text)

        if bg and state != "disabled" and hasattr(self, 'round_rect'):
            self.original_bg = bg
            self.canvas.itemconfig(self.round_rect, fill=bg) 
            
        if activebackground:
            self.hover_color = activebackground


class ModernRAGApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Gemini Multi-Chat System (Modern UI)")
        self.root.geometry("1100x750")
        self.root.minsize(800, 600) 
        self.root.configure(bg=COLORS["bg_main"])

        # Данные
        self.sessions = {} 
        self.current_session_id = None
        self.is_thinking = False 
        self.rainbow_color_index = 0 

        # Инициализация
        self.init_api()
        self.setup_chroma()
        
        # Интерфейс
        self.setup_layout()
        
        # --- ЗАПУСК АНИМАЦИИ ---
        self.animate_title_color()
        
        # Настройка контекстного меню (ПКМ -> Копировать)
        self.setup_context_menu()

        # Проверка папки
        if not os.path.exists(KNOWLEDGE_FOLDER):
            os.makedirs(KNOWLEDGE_FOLDER)

        self.load_sessions_from_file()

    def init_api(self):
        try:
            genai.configure(api_key=API_KEY)
            self.model = genai.GenerativeModel('gemini-2.5-flash')
            self.embed_model = "models/text-embedding-004"
        except Exception as e:
            messagebox.showerror("Ошибка API", f"{e}")

    def setup_chroma(self):
        self.chroma_client = chromadb.PersistentClient(path=DB_FOLDER)
        self.collection = self.chroma_client.get_or_create_collection(name="rag_collection")

    # --- UI LAYOUT ---
    def setup_layout(self):
        # 1. SIDEBAR (Слева)
        sidebar_color = COLORS["bg_sidebar"] 
        sidebar = tk.Frame(self.root, bg=sidebar_color, width=250) 
        sidebar.pack(side=tk.LEFT, fill=tk.Y)
        sidebar.pack_propagate(False)

        # Заголовок (Для анимации)
        self.lbl_title = tk.Label(sidebar, text="💎 Gemini Чат", bg=sidebar_color, fg=COLORS["accent_primary"], 
                 font=FONT_TITLE)
        self.lbl_title.pack(pady=(20, 10))

        # --- Кнопки создания чатов (Вверху) ---
        btn_frame = tk.Frame(sidebar, bg=sidebar_color)
        btn_frame.pack(fill=tk.X, padx=15, pady=(0, 10)) 
        
        tk.Label(btn_frame, text="НОВЫЙ ЧАТ", bg=sidebar_color, fg=COLORS["text_gray"], 
                 font=(FONT_FAMILY, 8)).pack(fill=tk.X, pady=(5, 5))

        create_frame = tk.Frame(btn_frame, bg=sidebar_color)
        create_frame.pack(fill=tk.X)
        
        self.create_round_button(create_frame, "RAG (База)", lambda: self.create_new_session("rag"), 
                                 COLORS["accent_primary"], COLORS["accent_hover"], width=80).pack(side=tk.LEFT, expand=True, fill=tk.X, padx=(0, 5))
        
        self.create_round_button(create_frame, "AI (Обычный)", lambda: self.create_new_session("normal"), 
                                 "#6B6E70", "#555555", width=80).pack(side=tk.RIGHT, expand=True, fill=tk.X, padx=(5, 0))


        # --- Список чатов (Рамка для списка) ---
        tk.Label(sidebar, text="МОИ СЕССИИ", bg=sidebar_color, fg=COLORS["text_gray"], 
                 font=(FONT_FAMILY, 8)).pack(fill=tk.X, padx=15, pady=(10, 5))

        listbox_frame = tk.Frame(sidebar, bg=COLORS["bg_sidebar"], highlightbackground=COLORS["border_color"], 
                                 highlightthickness=1, bd=0)
        listbox_frame.pack(fill=tk.BOTH, expand=True, padx=15, pady=0)
        
        self.chat_listbox = tk.Listbox(listbox_frame, bg=COLORS["bg_sidebar"], fg=COLORS["text_white"], 
                                       selectbackground=COLORS["list_select"], selectforeground=COLORS["text_white"],
                                       bd=0, highlightthickness=0, font=FONT_MAIN, activestyle="none",
                                       relief=tk.FLAT) 
        self.chat_listbox.pack(fill=tk.BOTH, expand=True, padx=1, pady=1) 
        
        self.chat_listbox.bind("<<ListboxSelect>>", self.on_chat_select)

        # --- Кнопки управления (Внизу) ---
        bottom_frame = tk.Frame(sidebar, bg=sidebar_color)
        bottom_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=15, pady=15)
        
        tools_frame = tk.Frame(bottom_frame, bg=sidebar_color)
        tools_frame.pack(fill=tk.X, pady=(0, 5))
        
        self.create_round_button(tools_frame, "📂 Файлы", self.add_files, "#5A5A5A", "#4A4A4A", width=80).pack(side=tk.LEFT, expand=True, fill=tk.X, padx=(0, 5))
        self.btn_rebuild_wrapper = self.create_round_button(tools_frame, "🔄 Обновить", self.start_ingestion, "#5A5A5A", "#4A4A4A", width=80)
        self.btn_rebuild_wrapper.pack(side=tk.RIGHT, expand=True, fill=tk.X, padx=(5, 0))
        
        # Кнопка удаления чата (220 = 250 - 30 (padx) — для центрирования)
        self.btn_delete_wrapper = self.create_round_button(bottom_frame, "🗑 Удалить чат", self.delete_current_chat, "#E74C3C", "#C0392B", width=220, height=25, padding=0)
        self.btn_delete_wrapper.pack(fill=tk.X, pady=(10, 0))


        # 2. MAIN AREA (Справа)
        main_frame = tk.Frame(self.root, bg=COLORS["bg_main"])
        main_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

        self.lbl_current_chat = tk.Label(main_frame, text="Выберите или создайте чат", 
                                         bg=COLORS["bg_main"], fg=COLORS["text_gray"], font=(FONT_FAMILY, 14, "bold"))
        self.lbl_current_chat.pack(pady=15)

        # Chat Display
        self.chat_display = scrolledtext.ScrolledText(main_frame, bg=COLORS["bg_main"], fg=COLORS["text_white"],
                                                      font=FONT_MAIN, bd=0, padx=20, pady=10, state="disabled", wrap=tk.WORD,
                                                      highlightthickness=0) 
        self.chat_display.pack(fill=tk.BOTH, expand=True, padx=20)
        
        # Теги цветов
        self.chat_display.tag_config("user", background=COLORS["chat_user"], foreground=COLORS["text_white"], 
                                     lmargin1=15, lmargin2=15, rmargin=150, wrap=tk.WORD, justify=tk.LEFT)
        self.chat_display.tag_config("bot", background=COLORS["chat_bot"], foreground=COLORS["text_white"], 
                                     lmargin1=150, lmargin2=15, rmargin=15, wrap=tk.WORD, justify=tk.LEFT)
                                     
        # Новый тег для метки "Вы/Бот"
        self.chat_display.tag_config("user_tag", foreground=COLORS["accent_primary"], font=FONT_ROLE_TAG)
        self.chat_display.tag_config("bot_tag", foreground="#2ECC71", font=FONT_ROLE_TAG)

        self.chat_display.tag_config("thinking", foreground="#F39C12", font=(FONT_FAMILY, 10, "italic")) 
        self.chat_display.tag_config("source", foreground="#6B6E70", font=(FONT_FAMILY, 8)) 

        # Input Area
        input_container = tk.Frame(main_frame, bg=COLORS["bg_main"])
        input_container.pack(fill=tk.X, padx=20, pady=20)

        self.input_field = tk.Entry(input_container, bg=COLORS["input_bg"], fg=COLORS["text_white"], 
                                    font=FONT_INPUT, bd=0, insertbackground=COLORS["text_white"], relief=tk.FLAT,
                                    highlightthickness=1, highlightcolor=COLORS["accent_primary"], highlightbackground=COLORS["input_bg"])
        self.input_field.pack(side=tk.LEFT, fill=tk.X, expand=True, ipady=12, padx=(0, 10)) 
        self.input_field.bind("<Return>", self.handle_send)

        # Кнопка отправки (Увеличена и пропорциональна, капсульный дизайн)
        self.send_btn_wrapper = self.create_round_button(input_container, "\u27A4", self.handle_send, 
                                                         COLORS["accent_primary"], COLORS["accent_hover"], 
                                                         width=50, height=35, corner_radius=30, padding=0) # Капсульная форма
        self.send_btn_wrapper.pack(side=tk.RIGHT)
        

    # Переключаемся на новый класс RoundButton
    def create_round_button(self, parent, text, command, color, hover_color, width=None, height=20, corner_radius=None, padding=5):
        btn_width = 220 if width is None else width
        radius = CORNER_RADIUS if corner_radius is None else corner_radius
        
        btn = RoundButton(parent, width=btn_width, height=height, corner_radius=radius, padding=padding, 
                          bg=color, fg=COLORS["text_white"], text=text, command=command, 
                          font=FONT_BUTTON, activebackground=hover_color)
            
        if text == "🔄 Обновить":
            self.btn_rebuild = btn
        
        return btn
    
    # --- РАДУЖНАЯ АНИМАЦИЯ ---
    def animate_title_color(self):
        new_color = RAINBOW_COLORS[self.rainbow_color_index]
        self.lbl_title.config(fg=new_color)
        
        self.rainbow_color_index = (self.rainbow_color_index + 1) % len(RAINBOW_COLORS)
        
        # Смена цвета каждые 500 мс (0.5 секунды)
        self.root.after(500, self.animate_title_color)


    # --- КОНТЕКСТНОЕ МЕНЮ (ПКМ) ---
    def setup_context_menu(self):
        self.context_menu = tk.Menu(self.root, tearoff=0, bg=COLORS["bg_sidebar"], fg=COLORS["text_white"])
        self.context_menu.add_command(label="Копировать", command=self.copy_selection, 
                                      activebackground=COLORS["accent_primary"], activeforeground=COLORS["text_white"])
        self.chat_display.bind("<Button-3>", self.show_context_menu)

    def show_context_menu(self, event):
        self.context_menu.post(event.x_root, event.y_root)

    def copy_selection(self):
        try:
            selected_text = self.chat_display.get("sel.first", "sel.last")
            self.root.clipboard_clear()
            self.root.clipboard_append(selected_text)
        except tk.TclError:
            pass

    # --- УПРАВЛЕНИЕ СЕССИЯМИ ---

    def create_new_session(self, type_):
        name = simpledialog.askstring("Новый чат", "Назовите чат:", parent=self.root)
        if not name: return

        session_id = str(uuid.uuid4())
        
        self.sessions[session_id] = {
            "id": session_id,
            "name": name, 
            "type": type_,
            "history": []
        }
        
        self.save_sessions_to_file()
        self.refresh_sidebar()
        self.current_session_id = session_id
        self.load_current_session()

    def delete_current_chat(self):
        if not self.current_session_id: return
        if messagebox.askyesno("Удаление", "Удалить этот чат?"):
            del self.sessions[self.current_session_id]
            self.current_session_id = None
            self.save_sessions_to_file()
            self.refresh_sidebar()
            self.chat_display.config(state="normal")
            self.chat_display.delete(1.0, tk.END)
            self.chat_display.config(state="disabled")
            self.lbl_current_chat.config(text="Чат удален", fg=COLORS["text_gray"])

    def refresh_sidebar(self):
        self.chat_listbox.delete(0, tk.END)
        for s_id, data in self.sessions.items():
            
            # --- СТИЛИЗАЦИЯ ДЛЯ LISTBOX ЧЕРЕЗ UNICODE ---
            if data['type'] == 'rag':
                # Книга для RAG (База знаний)
                prefix = "\U0001F4DA RAG: " 
            else:
                # Звездочка для AI (Обычный)
                prefix = "\U00002728 AI: " 
            
            display_text = f"{prefix}{data['name']}"
            self.chat_listbox.insert(tk.END, display_text)
            
    def on_chat_select(self, event):
        selection = self.chat_listbox.curselection()
        if not selection: return
        index = selection[0]
        
        keys = list(self.sessions.keys())
        if index < len(keys):
            self.current_session_id = keys[index]
            self.load_current_session()

    def load_current_session(self):
        data = self.sessions.get(self.current_session_id)
        if not data: return
        
        mode = "RAG (База знаний)" if data['type'] == 'rag' else "AI (Обычный)"
        self.lbl_current_chat.config(text=f"{data['name']} (Режим: {mode})", fg=COLORS["text_white"])
        self.chat_display.config(state="normal")
        self.chat_display.delete(1.0, tk.END)
        for msg in data["history"]:
            self._display_message(msg["text"], msg["role"])
        self.chat_display.config(state="disabled")
        self.chat_display.see(tk.END)

    def save_sessions_to_file(self):
        with open(HISTORY_FILE, "w", encoding="utf-8") as f:
            json.dump(self.sessions, f, ensure_ascii=False, indent=2)

    def load_sessions_from_file(self):
        if os.path.exists(HISTORY_FILE):
            try:
                with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                    self.sessions = json.load(f)
                self.refresh_sidebar()
                if self.sessions:
                    last_id = list(self.sessions.keys())[-1]
                    self.current_session_id = last_id
                    
                    # Логика для выбора сессии в Listbox
                    session_data = self.sessions[last_id]
                    if session_data['type'] == 'rag':
                         prefix = "\U0001F4DA RAG: "
                    else:
                         prefix = "\U00002728 AI: "
                         
                    name_to_find = f"{prefix}{session_data['name']}"

                    for i in range(self.chat_listbox.size()):
                        if self.chat_listbox.get(i) == name_to_find:
                            self.chat_listbox.selection_set(i)
                            break
                    
                    self.load_current_session()
            except: 
                pass 

    # --- ЛОГИКА ЧАТА ---

    def handle_send(self, event=None):
        if self.is_thinking: return 

        if not self.current_session_id:
            messagebox.showwarning("Внимание", "Сначала выберите или создайте чат слева!")
            return

        query = self.input_field.get().strip()
        if not query: return
        
        # 1. Очищаем ПОЛЕ ВВОДА 
        self.input_field.delete(0, tk.END) 
        
        # 2. Добавляем сообщение в историю сессии (ВАЖНО: Добавляем до отображения)
        self.add_message_to_history("user", query)
        
        # 3. Отображаем сообщение в окне чата
        self._display_message(query, "user")
        
        # 4. Запускаем поток для ответа
        threading.Thread(target=self.process_with_animation, args=(query,)).start()

    def process_with_animation(self, query):
        self.is_thinking = True
        self.root.after(0, lambda: self.input_field.config(state="disabled", fg=COLORS["text_gray"]))
        self.root.after(0, lambda: self.send_btn_wrapper.config(state="disabled"))
        threading.Thread(target=self.animate_thinking).start()

        session = self.sessions[self.current_session_id]
        response_text = ""
        
        try:
            if session["type"] == "rag":
                response_text = self.get_rag_response_debug(query)
            else:
                response_text = self.get_normal_response(query)
        except Exception as e:
            response_text = f"Ошибка: {e}"
        finally:
            self.is_thinking = False
            time.sleep(0.2) 
            self.root.after(0, lambda: self._finish_request(response_text))
            self.root.after(0, lambda: self.input_field.config(state="normal", fg=COLORS["text_white"]))
            self.root.after(0, lambda: self.send_btn_wrapper.config(state="normal", bg=COLORS["accent_primary"]))

    def _finish_request(self, text):
        self.clear_thinking_line()
        self.finalize_response(text)

    def animate_thinking(self):
        dots = 1
        self.chat_display.config(state="normal")
        self.chat_display.insert(tk.END, "\n")
        self.chat_display.insert(tk.END, "🤖 Печатаю.", "thinking") 
        self.chat_display.config(state="disabled")
        self.chat_display.see(tk.END)
        while self.is_thinking:
            time.sleep(0.5)
            if not self.is_thinking: break
            self.root.after(0, lambda d=dots: self.update_thinking_dots(d))
            dots = (dots % 3) + 1

    def update_thinking_dots(self, dots):
        if not self.is_thinking: return
        self.chat_display.config(state="normal")
        try:
            self.chat_display.delete("end-1c", "end-1c") 
        except tk.TclError:
             pass
        self.chat_display.insert(tk.END, f"{'.' * dots}", "thinking")
        self.chat_display.config(state="disabled")
        self.chat_display.see(tk.END)

    def clear_thinking_line(self):
        self.chat_display.config(state="normal")
        try:
            self.chat_display.delete("end-2l", tk.END)
        except tk.TclError:
             self.chat_display.delete("end-1l", tk.END)
        self.chat_display.config(state="disabled")


    def finalize_response(self, text):
        self.add_message_to_history("bot", text)
        self._display_message(text, "bot")
        self.save_sessions_to_file()

    # --- ГЕНЕРАЦИЯ ОТВЕТОВ ---

    def get_normal_response(self, query):
        # !!! ИСПРАВЛЕНИЕ ОШИБКИ 400: Заменяем внутреннюю роль 'bot' на 'model' для API !!!
        history_for_gemini = [{"role": m["role"].replace('bot', 'model'), "parts": [m["text"]]} 
                              for m in self.sessions[self.current_session_id]["history"][:-1]]
        
        chat = self.model.start_chat(history=history_for_gemini)
        response = chat.send_message(query)
        return response.text

    def get_rag_response_debug(self, query):
        safe_query_for_embedding = f"search query: {query}"

        query_vector = genai.embed_content(
            model=self.embed_model, 
            content=safe_query_for_embedding, 
            task_type="retrieval_query"
        )['embedding']

        # Извлекаем 5 наиболее релевантных фрагментов
        results = self.collection.query(query_embeddings=[query_vector], n_results=5)
        
        documents = results.get('documents', [[]])[0]
        metadatas = results.get('metadatas', [[]])[0]

        if not documents:
            return "В базе знаний нет информации по этому вопросу."

        context_parts = []
        sources = set()
        for doc, meta in zip(documents, metadatas):
            source = meta.get('source', 'Unknown')
            context_parts.append(f"[Источник: {source}]\n{doc}")
            sources.add(source)

        context = "\n".join(context_parts)
        
        
        # --- ЛОГИКА РАНДОМИЗАЦИИ И ПРОАКТИВНОСТИ ---
        normalized_query = query.strip().lower()
        is_greeting_query = any(trigger in normalized_query for trigger in GREETING_TRIGGERS)

        if is_greeting_query:
            # Новый промпт для ГЕНЕРАЦИИ УНИКАЛЬНОГО приветствия (свобода, ограниченная темой)
            prompt = (f"Ты — высококлассный эксперт по компьютерному оборудованию. Пользователь сказал: '{query}'. Ты нашел {len(documents)} релевантных фрагментов в базе знаний, которые содержат стиль общения и основные темы.\n"
                      f"Твоя задача: \n"
                      f"1. **Сгенерируй уникальное приветствие** в официальном, экспертном стиле, соответствующем твоей роли, и **не повторяющее** фразы из контекста слово в слово. Приветствие должно быть связано с компьютерным 'железом' (на основе КОНТЕКСТА).\n"
                      f"2. Затем, проанализируй КОНТЕКСТ и **проактивно предложи** пользователю 2-3 конкретные темы, категории или модели для обсуждения (например, 'RTX 4090', 'AMD Ryzen 9', 'Мышь Logitech G Pro X'), которые **явно упомянуты** в КОНТЕКСТЕ.\n"
                      f"3. **Строгое правило**: Твоя 'фантазия' ограничена только стилем приветствия. Все предлагаемые факты, категории и модели должны быть основаны **только** на предоставленном КОНТЕКСТЕ.\n"
                      f"КОНТЕКСТ:\n{context}")
        else:
            # Стандартный RAG промпт для фактической информации
            prompt = (f"Ты эксперт. Ответь на вопрос СТРОГО по контексту ниже.\n"
                      f"Если в контексте НЕТ ответа, напиши: 'В моих файлах нет информации об этом'.\n"
                      f"КОНТЕКСТ:\n{context}\n\nВОПРОС: {query}")
        
        
        resp = self.model.generate_content(prompt)
        
        full_response = resp.text
        
        # Добавляем источники только для фактических запросов
        if not is_greeting_query:
            full_response += f"\n\n\n📚 Источники: {', '.join(sorted(list(sources)))}"
            
        return full_response

    # --- ВСПОМОГАТЕЛЬНЫЕ ---

    def add_message_to_history(self, role, text):
        if self.current_session_id in self.sessions:
            self.sessions[self.current_session_id]["history"].append({"role": role, "text": text})

    def _display_message(self, text, role):
        self.chat_display.config(state="normal")
        self.chat_display.insert(tk.END, "\n") # Отступ перед сообщением
        
        if role == "user":
            # Добавляем метку "Вы"
            self.chat_display.insert(tk.END, "Вы: ", "user_tag")
            self.chat_display.insert(tk.END, f"{text}\n", "user")
        elif role == "bot":
            # Добавляем метку "Бот"
            self.chat_display.insert(tk.END, "Бот: ", "bot_tag")
            self.chat_display.insert(tk.END, f"{text}\n", "bot")
            
        self.chat_display.config(state="disabled")
        self.chat_display.see(tk.END)

    # --- INGESTION (ЗАГРУЗКА В БАЗУ) ---
    def normalize_text(self, text):
        return re.sub(r'\s+', ' ', text).strip()

    def chunk_text(self, text, size=CHUNK_SIZE, overlap=CHUNK_OVERLAP):
        tokens = text.split()
        chunks = []
        for i in range(0, len(tokens), size - overlap):
            chunk = " ".join(tokens[i:i + size])
            if chunk.strip(): 
                chunks.append(chunk)
        return chunks

    def add_files(self):
        files = filedialog.askopenfilenames(filetypes=[("Text Files", "*.txt")])
        if files:
            for file in files: shutil.copy(file, KNOWLEDGE_FOLDER)
            messagebox.showinfo("Успех", f"Добавлено файлов: {len(files)}.\nТеперь нажмите 'Обновить'!")

    def start_ingestion(self):
        self.btn_rebuild.config(state="disabled", text="⏳ Работаю...", bg="#404040")
        threading.Thread(target=self.process_ingestion).start()

    def process_ingestion(self):
        try:
            try:
                self.collection.delete(ids=self.collection.get()['ids'])
            except:
                pass 

            file_paths = [os.path.join(KNOWLEDGE_FOLDER, f) for f in os.listdir(KNOWLEDGE_FOLDER) if f.endswith(".txt")]
            if not file_paths:
                self.root.after(0, lambda: messagebox.showwarning("Пусто", "Папка knowledge_base пуста!"))
                return

            total = 0
            for path in file_paths:
                with open(path, "r", encoding="utf-8") as f: text = f.read()
                chunks = self.chunk_text(self.normalize_text(text))
                
                ids = []
                documents = []
                embeddings = []
                metadatas = []

                for i, chunk in enumerate(chunks):
                    safe_chunk_for_embedding = f"content: {chunk}"
                    
                    vec = genai.embed_content(
                        model=self.embed_model, 
                        content=safe_chunk_for_embedding, 
                        task_type="retrieval_document"
                    )['embedding']
                    
                    ids.append(f"{os.path.basename(path)}_{i}")
                    documents.append(chunk)
                    embeddings.append(vec)
                    metadatas.append({"source": os.path.basename(path)})
                    total += 1
                
                batch_size = 100
                for i in range(0, len(ids), batch_size):
                    self.collection.add(
                        ids=ids[i:i+batch_size], 
                        documents=documents[i:i+batch_size], 
                        embeddings=embeddings[i:i+batch_size], 
                        metadatas=metadatas[i:i+batch_size]
                    )
            
            print(f"--- ЗАГРУЖЕНО {total} ФРАГМЕНТОВ В БАЗУ ---\n")
            self.root.after(0, lambda: messagebox.showinfo("Готово", f"Обработано фрагментов: {total}"))
        except Exception as e:
            print(f"ОШИБКА ЗАГРУЗКИ: {e}")
            self.root.after(0, lambda: messagebox.showerror("Ошибка", str(e)))
        finally:
            self.root.after(0, lambda: self.btn_rebuild.config(state="normal", text="🔄 Обновить", bg="#5A5A5A"))

if __name__ == "__main__":
    root = tk.Tk()
    app = ModernRAGApp(root)
    root.mainloop()
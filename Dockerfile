FROM python:3.11-slim

WORKDIR /app

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    APP_PORT=5000 \
    DATA_DIR=/data \
    DB_PATH=/data/ncl_bowls.db \
    DISABLE_PREVIEW_BRIDGE=true \
    TZ=Europe/London

COPY requirements.txt ./
RUN pip install --no-cache-dir -r requirements.txt

COPY app.py ./
COPY static/ ./static/

RUN mkdir -p /data

VOLUME ["/data"]
EXPOSE 5000

# Single worker with multiple threads avoids SQLite write contention and keeps
# fallback session secrets consistent if SECRET_KEY is not explicitly provided.
CMD ["sh", "-c", "python3 -c 'import app; app.init_db()' && exec gunicorn --bind 0.0.0.0:${PORT:-${APP_PORT:-5000}} --workers 1 --threads 4 --timeout 60 app:app"]

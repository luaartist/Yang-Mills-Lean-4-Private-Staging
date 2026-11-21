FROM python:3.12-slim
RUN pip install --no-cache-dir "numpy>=2.0"
WORKDIR /app
COPY lattice/su3_hb_or.py lattice/su3_production_stream.py /app/lattice/
COPY su3_two_slice_blocking_sieve_audit.py su3_post_sieve_pdg_and_glueball_forensics.py /app/
ENV OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONUNBUFFERED=1
ENTRYPOINT ["python", "/app/lattice/su3_production_stream.py"]

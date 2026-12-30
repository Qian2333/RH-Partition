# syntax=docker/dockerfile:1
ARG OS_IMAGE=debian:bookworm-slim
FROM ${OS_IMAGE} AS runtime
ARG ELAN_INSTALLER=https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh
SHELL ["/bin/bash", "-eo", "pipefail", "-c"]
RUN apt-get update && apt-get install -y --no-install-recommends \
    bash build-essential ca-certificates curl git jq libgmp10 libatomic1 python3 ripgrep \
    tar unzip xz-utils zstd && rm -r /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan PATH="/opt/elan/bin:${PATH}" \
    OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
WORKDIR /opt/mathlib
COPY lean-toolchain lakefile.toml lake-manifest.json ./
RUN curl -fsSL --retry 4 "$ELAN_INSTALLER" | bash -s -- -y --no-modify-path --default-toolchain none && \
    elan toolchain install "$(cat lean-toolchain)" && elan default "$(cat lean-toolchain)" && \
    lean --version | grep -F 'version 4.35.0,'
ARG MATHLIB_CACHE_URL
RUN if [[ -n "$MATHLIB_CACHE_URL" ]]; then export MATHLIB_CACHE_GET_URL="$MATHLIB_CACHE_URL"; fi && \
    cp lake-manifest.json /opt/locked.json && lake exe cache get && \
    cmp /opt/locked.json lake-manifest.json && chmod -R a+rX /opt/elan /opt/mathlib && \
    rm -r /root/.cache/mathlib
ENV PATH="/opt/elan/toolchains/leanprover--lean4---v4.35.0/bin:${PATH}" \
    LEAN_PATH="/opt/mathlib/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/opt/mathlib/.lake/packages/Qq/.lake/build/lib/lean:/opt/mathlib/.lake/packages/aesop/.lake/build/lib/lean:/opt/mathlib/.lake/packages/batteries/.lake/build/lib/lean:/opt/mathlib/.lake/packages/importGraph/.lake/build/lib/lean:/opt/mathlib/.lake/packages/mathlib/.lake/build/lib/lean:/opt/mathlib/.lake/packages/plausible/.lake/build/lib/lean:/opt/mathlib/.lake/packages/proofwidgets/.lake/build/lib/lean" \
    LAKE_NO_NETWORK=1 LEAN_NUM_THREADS=1
WORKDIR /work
CMD ["/bin/bash"]

FROM runtime AS catalog
ARG WORKERS=2
WORKDIR /opt/rh
COPY LICENSE NOTICE ATTRIBUTION.md partition_plan.json interface_sha256.json ./
COPY interfaces/ interfaces/
COPY scripts/build_interfaces.py scripts/
COPY verifier/runtime.py verifier/
COPY docker/select_interfaces.py docker/
RUN python3 scripts/build_interfaces.py --output /opt/rh/cache --workers "$WORKERS"
ENV RH_CACHE=/opt/rh/cache
WORKDIR /work

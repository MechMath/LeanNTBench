# Build ONLY with an extracted release export as context, never the repository.
FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git zstd libgmp10 python3 build-essential && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
WORKDIR /benchmark
COPY lean-toolchain /benchmark/lean-toolchain
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh -o /elan-init.sh && sh /elan-init.sh -y --default-toolchain none && elan toolchain install "$(cat lean-toolchain)" && rm /elan-init.sh
COPY . /benchmark/
RUN git config --system --add safe.directory '*' && lake exe cache get && lake build Bench Common BenchmarkTarget
ARG RELEASE_SHA256
LABEL org.leanntbench.release-sha256=$RELEASE_SHA256
ENV HOME=/tmp
USER 65534:65534

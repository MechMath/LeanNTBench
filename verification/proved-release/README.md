# Replaying the evaluated 707-target release

The evaluated source manifest has SHA-256 `028370b66137d55b51764cba191118516b34ca079f585550d36a5e098a151c86`. The [image receipt](image.json), [build log](build.log), [portable rebuild log](portable-rebuild.log) and [negative test log](changed-negative.log) document the recorded Linux amd64 environment.

To build an image from public dependencies, first follow the [export instructions](../../evaluation/README.md). From the repository root run the following commands with Docker and network access for dependency installation.

```sh
docker build -f verification/proved-release/Dockerfile \
  --build-arg RELEASE_SHA256="$(sha256sum .workspace/eval-export/SOURCE-MANIFEST.json | cut -d ' ' -f 1)" \
  -t leanntbench-paper:v1 .workspace/eval-export
image_id=$(docker image inspect leanntbench-paper:v1 --format '{{.Id}}')
python3 scripts/validate_export.py .workspace/eval-export --image "$image_id"
python3 reproduction/replay.py Sol NT-0284 --paper-1202 --image "$image_id"
```

For an offline build with a prepared local Lean toolchain and cached, locked Lake packages, see [build_image.py](../build_image.py). Rebuilt image IDs can differ. The replay script checks the manifest label, candidate proof hashes, kernel verdict, checked declarations and permitted axioms.

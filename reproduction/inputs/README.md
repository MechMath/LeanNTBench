# Input versions

| Version | Contents | SHA-256 of source manifest |
|---|---|---|
| Evaluated (`bench-proved-472-v1` in the paper) | [Bench](../../Bench/) and [manifest](../../snapshots/release.json) | `028370b66137d55b51764cba191118516b34ca079f585550d36a5e098a151c86` |
| Annotated | [Statement-only source export](annotated-statements.tar.gz), including the completed natural-language annotations | `8fe0ae5275fd25aa51040dc050d79bb925e92cc850b780f4fd3d9b737645e7b2` |
| Earlier experimental inputs | [474 original statement files and their manifest](historical.zip) | See `snapshots/release.json` inside the ZIP |

The evaluated and annotated versions differ in 20 statement files. The 25 changed experimental inputs reported in the paper refer to the comparison between the earlier experiment and the evaluated version. The original evaluated snapshot came from commit `28817a5c4a8261598e22a006de8d8bfd3ded6b23`. The annotated version came from `905e7064bcb552f7c8e14e77964ba71fc1ac121c`.

To read the annotated files, extract the archive into an empty directory and open the corresponding `Bench/<tier>/<name>.lean`. In that directory run `python3 scripts/release.py check` to verify the annotated export.

The distributed statement archives include the Apache 2.0 license accompanying the vendored Lean sources. The frozen source manifests and problem bytes are unchanged.

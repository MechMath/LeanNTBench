# NT-0311: restore the pro-abelian target

Source: Neukirch, Algebraic Number Theory, IV.6 Exercise 12, printed p. 308
(PDF page index 318 of the cached source).
Previous PR758 head: ed6c4e2c8b2dda0d37246e19963596365ac4eea1.

The previous statement explicitly forgot the topology and asserted only a
modulation of abstract abelian groups. The source requires values in pro-abelian
groups. The replacement uses the shared finite continuous G-set category and
GModulation definition, and additionally asks for compact Hausdorff totally
disconnected additive-group topologies with continuous pull and push maps.
The topology data are existential conclusions, not exercise hypotheses.

On every connected G-set, an additive homeomorphism identifies its value with
the actual topological abelianization of a point stabilizer. The existing
IsPiAbModulation predicate pins every connected map to the actual transfer
and inclusion maps, including conjugation under change of base point.
Thus both the maps and topology are specified by the source's constructions.
Finite disjoint-union additivity is topological as well: a continuous bijection
from a compact space to a Hausdorff space is a homeomorphism.

New Common/ClassField/ProfiniteModulation.lean contains only the topology-data
structure. It constructs no modulation or topology, and includes no proof
helpers. Existing Modulation and NormCompletion dependencies are reused.
Independent source/interface review passed. The dependency closure builds
(with pre-existing unused-section-variable warnings in Modulation); the new
module is warning-free, and the statement has one intended exercise hole.
This is not a completed proof or acceptance into main Bench.

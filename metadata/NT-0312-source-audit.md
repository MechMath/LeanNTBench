# NT-0312: shared modulation definitions and universal-norm proof

Source: Neukirch IV.6 Exercise 13, printed p. 308, with the profinite group G
ambient setting of Chapter IV. The old PR759 head was
`da093e235df82ab10952711085e0f5e8460e9f96`.

The statement reuses the existing Common finite continuous G-set category,
GModulation, GModulationHom and IsGaloisMap definitions instead of duplicating
them. Its conclusion is unchanged: a submodulation with injective components
whose image on each connected object is the intersection of all Galois-cover
norm images. The old file omitted the ambient profinite conditions on G;
these are now explicit as compactness, Hausdorffness and total disconnectedness.
They come from the source's ambient group setting, not a proof convenience
or a hypothesis asserting the desired universal-norm properties.

Independent source/interface review confirmed this encoding and the ambient
conditions. The proof constructs the submodulation as the kernel of the
canonical regular-cover norm completion map. It proves kernel modulation laws
and identifies the kernel on connected objects with precisely the requested
intersection. All new proof support stays in solutions. Existing tracked
Common/RegularNormCompletion is reused, with no new Common declarations.

Standalone solution compilation is warning-free, and the full target depends
only on propext, Classical.choice and Quot.sound. The statement retains one
intended exercise hole and remains in review, not accepted into main Bench.

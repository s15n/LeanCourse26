## Project structure

Names are still temporary (conventions are also not followed yet), but this is an outline of the structure

### `Project.lean`

- `FiniteSubsetSpace`
  defines the main structure about which stuff is going to be proven. The main results are:

  - several results that are combined in `exp_functor` (which needs(?)/uses `Classical` unlike its partial results). It shows that "`FiniteSubsetSpace`" is an endofunctor in the category of topological spaces.

    - `exp_obj` wraps `topFSS`

    - `exp_hom` wraps `inducedMap` and `continuous_induces_continuous`

  - `fss_compact` shows compactness of the finite subset space

  - `exp_preserves_homotopy` shows that homotopies can be lifted through the functor, `exp_homotopy` is the construction

  - `fss_hausdorff` shows the Hausdorff ("T2") property of the finite subset space

  - `continuousCanonical` will prove that the canonical map is continuous (it is similar to `Q`)

- `Q` and `Q_surjective` are helpers

- everything from `OrderedConfig` on is beyond the scope of this project, but somehow related. It is going to be removed.

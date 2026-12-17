import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Topology.Category.TopCat.Basic

-- 17.11.

section Def1

-- TODO: Naming conventions: Propositions CamelCase, rest snake_case?

-- TODO: simp with "only" when not final

-- TODO: where can I remove DecidableEq?

-- TODO: switch order to k X
-- 23.11.: refactor this
--variable (X : Type*) [TopologicalSpace X] [DecidableEq X] (k : ℕ)

-- Λ : FiniteSubsetSpace means
--   Λ is a finite subset of X with 0 < #Λ ≤ k
-- expₖX
-- exception: exp₀X := ∅ (by lecture: rather use nonsensical than constraints)

-- Decisions:
-- Use a wrapper around Finset X with constraints on the cardinality
-- Allow k = 0 with a "nonsensical" value rather than this structure taking a
--   propositional parameter
-- Do not depend on any type classes here, take them as a parameter when actually used

structure FiniteSubsetSpace
    (k : ℕ) (X : Type*)
    --[TopologicalSpace X]
    --[DecidableEq X]
    where
  finiteSubset : Finset X
  nonempty : 0 < k → finiteSubset.Nonempty
  card_le : finiteSubset.card ≤ k -- TODO: Notation "#" ?

-- TODO: Coercion?

-- This doesn't seem to do anything
instance {k : ℕ} {X: Type*} : CoeOut (FiniteSubsetSpace k X) (Finset X) where
  coe Λ := Λ.finiteSubset

#click_suggestions

-- if X = ∅, then expₖ∅ = ∅ and also ∅ᵏ = ∅
def Q
    {k : ℕ} {X: Type*}
    --[TopologicalSpace X]
    [DecidableEq X]
    (x : Fin k → X) :
    FiniteSubsetSpace k X where
  finiteSubset := Finset.univ.image x -- {x 1, ..., x k} Finset X
  nonempty := by
    intro hk
    simp [Fin.pos_iff_nonempty.mp hk]
  card_le := by
    lia [@Finset.card_image_le _ _ Finset.univ x _, Finset.card_fin k]

variable {k : ℕ} {X: Type*} [DecidableEq X]
#check (@Q k X _)

-- 18.11.

-- Decisions:
-- maybe due to my lack of experience I forced the construction by using
--  lists. It does not really look very good yet imo.

-- better? (also 20.11.)
lemma Q_surjective
    {k : ℕ} {X: Type*} [DecidableEq X] :
    Function.Surjective (@Q k X _) := by
  by_cases hk : 0 < k
  · intro Λ
    have hx : Λ.finiteSubset.Nonempty := Λ.nonempty hk
    --let x₀ := hx.choose
    let x_list_short := Λ.finiteSubset.toList
    --let Λ' := x_list_short.toFinset
    --have : Λ' = Λ.finiteSubset := by
    --  exact Finset.toList_toFinset Λ.finiteSubset
    have h_x_ls_l : x_list_short.length = Λ.finiteSubset.card := by
      exact Finset.length_toList Λ.finiteSubset
    have : 0 < x_list_short.length := by calc
      x_list_short.length = Λ.finiteSubset.card := by assumption
                        _ > 0 := by exact Finset.card_pos.mpr hx
    let x₀ := x_list_short.get ⟨0, by assumption⟩
    let x_rest := List.replicate (k - x_list_short.length) x₀
    let x_list := x_list_short ++ x_rest
    have hxlk : x_list.length = k := by
      calc x_list.length
        _ = x_list_short.length + x_rest.length := by
          exact List.length_append
        _ = x_list_short.length + (k - x_list_short.length) := by
          unfold x_rest
          rw [List.length_replicate]
        _ = (k - x_list_short.length) + x_list_short.length := by lia
        _ = k := by
          refine Nat.sub_add_cancel ?_
          rw [h_x_ls_l]
          exact Λ.card_le
    let x : Fin k → X := fun i ↦ x_list.get (Fin.cast hxlk.symm i)
    use x
    have hIm : Finset.image x Finset.univ = Λ.finiteSubset := by
      ext a
      simp
      constructor
      · intro ha
        obtain ⟨i, hi⟩ := ha
        have h1 : x i ∈ x_list := by simp [x]
        have h2 : x i ∈ x_list_short ++ x_rest := by exact h1
        have h3 : x i ∈ x_list_short := by
          simp at h2
          obtain hrs | hr := h2
          · assumption
          · have h21 : x i = x₀ := by
              unfold x_rest at hr
              simp at hr
              exact hr.right
            rw [h21, Finset.mem_toList]
            --exact hx.choose_spec
            suffices x₀ ∈ Λ.finiteSubset.toList by exact Finset.mem_toList.mp this
            unfold x₀
            apply List.get_mem
        rw [Finset.mem_toList] at h3
        rwa [← hi]
      · intro ha
        rw [← Finset.mem_toList, List.mem_iff_get] at ha
        obtain ⟨i, hai⟩ := ha
        let i' : Fin k := Fin.castLE (by
          calc Λ.finiteSubset.toList.length
            _ = Λ.finiteSubset.card := by exact Finset.length_toList Λ.finiteSubset
            _ ≤ k := Λ.card_le
          ) i
        use i'
        unfold x x_list
        have : x_list_short.get i = a := by
          unfold x_list_short
          exact hai
        simp
        rwa [List.getElem_append_left (by
          calc i'.val
            _ = i.val := by rfl
            _ < Λ.finiteSubset.toList.length := i.isLt
        )]
    simp [Q, hIm]
  · replace hk : k = 0 := by lia
    intro y
    have hy : y.finiteSubset = ∅ := by
      rw [← Finset.card_eq_zero]
      have := y.card_le
      lia
    use fun i ↦ by
      rw [hk] at i
      apply Fin.pos at i
      exfalso
      contradiction
    simp [Q]
    congr
    simp [hy, hk]


-- 17.11.

end Def1

-- TODO: name
instance topFSS
  {k : ℕ} {X : Type*} [TopologicalSpace X] [DecidableEq X] :
  TopologicalSpace (FiniteSubsetSpace k X) :=
  TopologicalSpace.coinduced Q inferInstance

#check topFSS

section Def2

-- This is quite useless as it is just the composition with the canonical map

/-def inducedMap'
    {X Y : Type*} [DecidableEq X]
    {k : ℕ}
    (f : Fin k → Y → X) :
    Y → FiniteSubsetSpace k X :=
  fun y ↦ {
    finiteSubset := Finset.univ.image (fun i ↦ f i y)
    nonempty := by
      intro hk
      simp [Fin.pos_iff_nonempty.mp hk]
    card_le := by
      -- ?
      have := @Finset.card_image_le _ _ Finset.univ (fun i ↦ f i y) _
      have := Finset.card_fin k
      lia
  }-/

-- This: 17.12.
def canonicalMap
    {X : Type*}
    (k : ℕ) :
    X → FiniteSubsetSpace k X :=
  fun x ↦ {
    finiteSubset := {x' ∈ {x} | 0 < k} -- more complicated form of {x} in case k = 0
    nonempty := by
      intro hk
      simp [hk]
    card_le := by
      by_cases hk : 0 < k <;> simp [hk]
      lia
  }

-- expₖf : expₖX → expₖY
def inducedMap
    {X Y : Type*} [DecidableEq Y]
    (k : ℕ) (f : X → Y) :
    FiniteSubsetSpace k X → FiniteSubsetSpace k Y :=
  fun Λ ↦ {
    finiteSubset := Λ.finiteSubset.image f
    nonempty := by
      intro hk
      simpa using Λ.nonempty hk
    card_le := by
      transitivity Λ.finiteSubset.card
      · exact Finset.card_image_le
      · exact Λ.card_le
  }

-- TODO: they are continuous if induced by continuous

-- 18.11.

--open Classical

#click_suggestions

-- This: 17.12.
lemma canonicalContinuous
    {X : Type*} [DecidableEq X] [TopologicalSpace X]
    (k : ℕ) :
    Continuous (@canonicalMap X k) := by
  unfold canonicalMap
  by_cases hk : 0 < k
  · simp [hk]
    sorry
  · simp [hk]
    sorry

-- TODO: Name, type
lemma continuous_induces_continuous
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {f : X → Y}
    (hf : Continuous f) :
    Continuous (inducedMap k f) := by
  /-
  A more general suggestion: Look into the universal property of TopologicalSpace.coinduced.

  The topology on your FiniteSubsetSpace is defined using coinduced Q. Consequently, there should be a way to express continuity of a function out of this space directly through the continuity of its composition with Q.

  That is the right abstraction to use here.
  -/
  let expf := inducedMap k f

  apply continuous_coinduced_dom.mpr
  let fk : (Fin k → X) → (Fin k → Y) := fun x ↦ f ∘ x
  have hfk : Continuous fk := by
    exact Pi.continuous_postcomp hf
  have hQf : Q ∘ fk = expf ∘ Q := by
    ext x
    simp [fk, expf, inducedMap, Q, Finset.image_comp]
  rw [← hQf]
  refine Continuous.comp continuous_coinduced_rng hfk

  /-let fk : (Fin k → X) → (Fin k → Y) := fun x ↦ f ∘ x
  have hfk : Continuous fk := by
    exact Pi.continuous_postcomp hf
  have hQf : Q ∘ fk = expf ∘ Q := by
    ext x
    simp [fk, expf, inducedMap, Q, Finset.image_comp]
  constructor
  intro U hU
  have : IsOpen (Q ⁻¹' U) := by
    rw [← isOpen_coinduced]
    exact hU
  have : IsOpen (fk ⁻¹' (Q ⁻¹' U)) := by
    apply IsOpen.preimage hfk
    assumption
  have h_preimQ : IsOpen (Q ⁻¹' (expf ⁻¹' U)) := by
    rwa [← Set.preimage_comp, ← hQf, Set.preimage_comp]
  rwa [← isOpen_coinduced] at h_preimQ-/

#check continuous_coinduced_dom

-- 17.11.

end Def2

--open Classical

open CategoryTheory

#click_suggestions

-- push 20.11.

def exp_obj (k : ℕ) (X : TopCat) [DecidableEq X] : TopCat where
  carrier := FiniteSubsetSpace k X
  str := inferInstance

def exp_hom
    (k : ℕ) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq X] [DecidableEq Y]
    (f : C(X, Y)) :
    C(FiniteSubsetSpace k X, FiniteSubsetSpace k Y) where
  toFun := inducedMap k f
  continuous_toFun := continuous_induces_continuous f.continuous

-- pop 20.11.

open Classical in
noncomputable def exp_functor (k : ℕ) : TopCat ⥤ TopCat where
  obj X := exp_obj k X
  map f := TopCat.ofHom (exp_hom k f.hom)
  map_id X := by
    ext Λ
    simp [exp_hom, inducedMap]
    congr
  map_comp f g := by
    ext Λ
    simp [exp_hom, inducedMap, Finset.image_comp]
    congr

#click_suggestions

theorem fss_compact
    {X : Type*} [TopologicalSpace X] [DecidableEq X]
    {k : ℕ}
    (hX : CompactSpace X) : CompactSpace (FiniteSubsetSpace k X) := by
  have hcompact : IsCompact ((@Q k X _) '' Set.univ) :=
    isCompact_univ.image continuous_coinduced_rng
  have q_surjective : (@Q k X _) '' Set.univ = Set.univ := by
    apply Set.image_univ_of_surjective
    exact Q_surjective
  rwa [← isCompact_univ_iff, ← q_surjective]


--variable {X : Type*} [TopologicalSpace X] {k : ℕ}
--#check CompactSpace (FiniteSubsetSpace X k)

-- TODO: homotopy

-- TODO: Hausdorff

-- TODO: rename hypotheses

-- 21.11.

def exp_homotopy_fun
    {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq Y]
    (k : ℕ)
    (H : unitInterval × X → Y) :
    unitInterval × FiniteSubsetSpace k X → FiniteSubsetSpace k Y := fun tΛ ↦ {
    finiteSubset := tΛ.2.finiteSubset.image (H.curry tΛ.1)
    nonempty := by
      intro hk
      simpa using tΛ.2.nonempty hk
    card_le := by
      grw [Finset.card_image_le] -- TODO: see if grw is applicable anywhere else
      exact tΛ.2.card_le
  }

-- TODO: "def" lemma? Here or anywhere?

noncomputable def exp_homotopy
    {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq X] [DecidableEq Y]
    (k : ℕ) {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) :
    ContinuousMap.Homotopy (exp_hom k f) (exp_hom k g) where
  toFun := exp_homotopy_fun k H
  -- TODO: the following two are the same
  map_zero_left := by
    intro Λ
    simp [exp_hom]
    unfold inducedMap
    congr
    simp [exp_homotopy_fun]
    ext x
    simp
  map_one_left := by
    intro Λ
    simp [exp_hom]
    unfold inducedMap
    congr
    simp [exp_homotopy_fun]
    ext x
    simp
  continuous_toFun := by
    -- TODO: shorthands for these functions? also for the other proof
    let H' := exp_homotopy_fun k H
    let Hk : (Fin k → (unitInterval × X)) → (Fin k → Y) := fun tx ↦ H ∘ tx
    have cont_Hk : Continuous Hk := by
      unfold Hk
      apply Pi.continuous_postcomp
      exact H.continuous
    let id_times_Q : (unitInterval × (Fin k → X)) → (unitInterval × FiniteSubsetSpace k X) := fun tx ↦ (tx.1, Q (tx.2))
    have cont_id_times_Q : Continuous id_times_Q := by
      unfold id_times_Q
      simp
      constructor
      · exact continuous_fst
      · apply Continuous.snd'
        exact continuous_coinduced_rng
    let iso : ((Fin k → unitInterval) × (Fin k → X)) → (Fin k → (unitInterval × X)) :=
      fun tx i ↦ (tx.1 i, tx.2 i)
      --fun tx ↦ Equiv.arrowProdEquivProdArrow.symm tx.1 tx.2
    have cont_iso : Continuous iso := by
      unfold iso
      rw [continuous_pi_iff]
      intro i
      rw [continuous_prodMk]
      have h1 : ∀ i : Fin k, Continuous fun tx : ((Fin k → unitInterval) × (Fin k → X)) ↦ tx.1 i := by
        rw [← continuous_pi_iff]
        exact continuous_fst
      have h2 : ∀ i : Fin k, Continuous fun tx : ((Fin k → unitInterval) × (Fin k → X)) ↦ tx.2 i := by
        rw [← continuous_pi_iff]
        exact continuous_snd
      exact ⟨h1 i, h2 i⟩
    let ids : (unitInterval × (Fin k → X)) → ((Fin k → unitInterval) × (Fin k → X)) := fun tx ↦ (fun _ ↦ tx.1, fun i ↦ tx.2 i)
    have cont_ids : Continuous ids := by
      unfold ids
      rw [continuous_prodMk]
      constructor
      · rw [continuous_pi_iff]
        intro _
        exact continuous_fst
      · exact continuous_snd
    have comm_rect : H' ∘ id_times_Q = Q ∘ Hk ∘ iso ∘ ids := by
      ext tx
      simp [Hk, iso, ids, H', id_times_Q, exp_homotopy_fun, Q]
      -- H(t)({x1,...}) = {H(t,x1),...}
      ext y
      constructor
      · intro hy
        rw [Finset.mem_image] at hy ⊢
        obtain ⟨x, ⟨hx1, hx2⟩⟩ := hy
        rw [Finset.mem_image] at hx1
        obtain ⟨i, ⟨hi', hi⟩⟩ := hx1
        use i, hi'
        simpa [hi] using hx2
      · intro hy
        rw [Finset.mem_image] at hy ⊢
        obtain ⟨i, ⟨hi', hi⟩⟩ := hy
        use tx.2 i
        simpa using hi
    rw [continuous_def]
    intro U hU
    have cont_path1 : Continuous (Q ∘ Hk ∘ iso ∘ ids) := by
      rw [← continuous_coinduced_dom]
      sorry
    have : IsOpen ((Q ∘ Hk ∘ iso ∘ ids) ⁻¹' U) := by
      exact cont_path1.isOpen_preimage U hU
    have : IsOpen ((H' ∘ id_times_Q) ⁻¹' U) := by
      rwa [comm_rect]
    have : IsOpen (id_times_Q ⁻¹' (H' ⁻¹' U)) := by
      rwa [← Set.preimage_comp]
    rw [← isOpen_coinduced] at this
    rw [show exp_homotopy_fun k H = H' by rfl]
    sorry



theorem exp_preserves_homotopy
    {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq X] [DecidableEq Y]
    {k : ℕ} {f g : C(X, Y)}
    (f_hom_g : ContinuousMap.Homotopic f g) :
    ContinuousMap.Homotopic (exp_hom k f) (exp_hom k g) := by
  unfold ContinuousMap.Homotopic at f_hom_g ⊢
  obtain ⟨homotopy⟩ := f_hom_g
  exact ⟨exp_homotopy k homotopy⟩

theorem fss_hausdorff
    {X : Type*} [TopologicalSpace X] [DecidableEq X]
    {k : ℕ}
    (hX : T2Space X) : T2Space (FiniteSubsetSpace k X) where
      t2 := by
        unfold Pairwise
        intro S T hST

        have s : X := sorry
        have hs : s ∈ S.finiteSubset := sorry
        have hs : s ∉ T.finiteSubset := sorry

        have T_preimage_prop := (Set.mem_range.mp (Q_surjective T))
        let T_tuple : (Fin k → X) := T_preimage_prop.choose
        have hsT : s ∉ (Q T_tuple).finiteSubset := by
          simpa [T_tuple, T_preimage_prop.choose_spec]

        have UVi_prop (i : Fin k) :
            ∃ Ui Vi,
            IsOpen Ui ∧ IsOpen Vi ∧ s ∈ Ui ∧ (T_tuple i) ∈ Vi ∧ Disjoint Ui Vi := by
          let ti := T_tuple i
          have hst : s ≠ ti := by sorry
          exact hX.t2 hst

        let Ui (i : Fin k) := (UVi_prop i).choose
        let Vi (i : Fin k) := (UVi_prop i).choose_spec.choose
        have hUVi (i : Fin k) :
            IsOpen (Ui i) ∧ IsOpen (Vi i) ∧ (s ∈ (Ui i)) ∧ ((T_tuple i) ∈ (Vi i)) ∧ Disjoint (Ui i) (Vi i) :=
          (UVi_prop i).choose_spec.choose_spec

        let U := ⋂ i : Fin k, Ui i
        let V := ⋃ i : Fin k, Vi i
        have hUV1 (i : Fin k) : IsOpen U := by
          apply isOpen_iInter_of_finite
          intro j
          exact (hUVi j).1
        have hUV2 (i : Fin k) : IsOpen V := by
          apply isOpen_iUnion
          intro j
          exact (hUVi j).2.1
        have hUV3 (i : Fin k) : s ∈ U := by
          rw [Set.mem_iInter]
          intro j
          exact (hUVi j).2.2.1
        have hUV4 (i : Fin k) : (T_tuple i) ∈ V := by
          rw [Set.mem_iUnion]
          use i
          exact (hUVi i).2.2.2.1
        have hUV5 (i : Fin k) : Disjoint U V := by
          rw [Set.disjoint_iUnion_right]
          intro j p hp hp'
          rw [Set.subset_iInter_iff] at hp
          specialize hp j
          have h_disj := (hUVi j).2.2.2.2
          exact h_disj hp hp'

        let U_times_X_pow : Set (Fin k → X) := {x | x ⟨0, by sorry⟩ ∈ U}
        let V_pow : Set (Fin k → X) := {x | ∀ i, x i ∈ V}
        let QU := Q '' U_times_X_pow
        let QV := Q '' V_pow
        use QU, QV
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · sorry
        · sorry
        · sorry
        · sorry
        · sorry


/-have := by
  rw [t2_iff_nhds]
  intro S T
  contrapose
  intro hST
  simp
  rw [Filter.inf_eq_bot_iff]
  have s : X := sorry
  have hs : s ∈ S.finiteSubset := sorry
  have hs : s ∉ T.finiteSubset := sorry

  have T_preimage_prop := (Set.mem_range.mp (Q_surjective T))
  let T_tuple : (Fin k → X) := T_preimage_prop.choose
  have hsT : s ∉ (Q T_tuple).finiteSubset := by
    simpa [T_tuple, T_preimage_prop.choose_spec]

  let := hX.t2

  let UVi (i : Fin k) : (nhds s).sets × (nhds (T_tuple i)).sets := sorry

  /-have UV' :
  have UV : ∀ t ∈ T.finiteSubset, nhds s ⊓ nhds t = ⊥ := by
    intro t ht
    rw [t2_iff_nhds] at hX
    have hst : ¬s = t → ¬(nhds s ⊓ nhds t).NeBot := by contrapose; exact hX
    simp at hst
    specialize hst sorry
    exact hst
  have U_f : Set X := sorry
  have V_f : Set X := sorry
  have hU : U_f ∈ nhds s := by sorry
  have hV : V_f ∈ nhdsSet T.finiteSubset := by sorry
  rw [mem_nhds_iff] at hU
  obtain ⟨U, hU⟩ := hU
  rw [mem_nhdsSet] at hV
  obtain ⟨V, hV⟩ := hV
  let U_times_X_pow : Set (Fin k → X) := {x | x ⟨0, by sorry⟩ ∈ U}
  let V_pow : Set (Fin k → X) := {x | ∀ i, x i ∈ V}
  let QU := Q '' U_times_X_pow
  let QV := Q '' V_pow
  use QU, by sorry, QV, by sorry
  apply Disjoint.inter_eq
  apply Set.disjoint_image_image
  intro x hx y hy
  have : ∀ l ∈ (Q y).finiteSubset, l ∈ V := by sorry
  have : ∃ l ∈ (Q x).finiteSubset, l ∉ V := by sorry
  have : (Q x).finiteSubset ≠ (Q y).finiteSubset := by sorry
  intro hQ
  have : (Q x).finiteSubset = (Q y).finiteSubset := by congr
  contradiction-/-/

def OrderedConfig (k : ℕ) (X : Type*) :=
  {f : Fin k → X // Function.Injective f}

instance topOC
    {k : ℕ} {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (OrderedConfig k X) :=
  instTopologicalSpaceSubtype

def actPerm
    {k : ℕ} {X : Type*}
    (σ : Equiv.Perm (Fin k)) (x : OrderedConfig k X) :
    OrderedConfig k X where
  val := x.val ∘ σ
  property := by
    rw [Equiv.injective_comp]
    exact x.property

def UnorderedConfigSetoid (k : ℕ) (X : Type*) : Setoid (OrderedConfig k X) where
  r x y := ∃ σ : Equiv.Perm (Fin k), actPerm σ x = y
  iseqv := {
    refl x := by
      use Equiv.refl (Fin k)
      congr
    symm := by
      intro x y hσ
      obtain ⟨σ, hσ⟩ := hσ
      use Equiv.symm σ
      unfold actPerm at hσ ⊢
      congr 1
      obtain ⟨_⟩ := hσ
      rw [Equiv.comp_symm_eq]
    trans := by
      intro x y z hσ hτ
      obtain ⟨σ, hσ⟩ := hσ
      obtain ⟨τ, hτ⟩ := hτ
      use Equiv.trans τ σ
      unfold actPerm at hσ hτ ⊢
      congr 1
      unfold Equiv.trans
      simp
      obtain ⟨_⟩ := hσ
      obtain ⟨_⟩ := hτ
      simp
      rw [Function.comp_assoc]
  }

def UnorderedConfig (k : ℕ) (X : Type*) :=
 Quotient (UnorderedConfigSetoid k X)

instance topUC
    {k : ℕ} {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (UnorderedConfig k X) :=
  instTopologicalSpaceQuotient

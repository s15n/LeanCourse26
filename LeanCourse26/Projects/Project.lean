import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Topology.Category.TopCat.Basic

-- 17.11.

-- stuff to try out from the lecture:
-- - fun_prop tactic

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
-- This type is not constructable for k = 0
-- Do not depend on any type classes here, take them as a parameter when actually used

structure FiniteSubsetSpace
    (k : ℕ) (X : Type*)
    --[TopologicalSpace X]
    --[DecidableEq X]
    where
  finiteSubset : Finset X
  -- removing "0 < k →" would make k = 0 just impossible! (21.12.)
  -- but it makes the definition of Q a lot worse
  nonempty : 0 < k → finiteSubset.Nonempty
  card_le : finiteSubset.card ≤ k -- TODO: Notation "#" ?

-- 20.12. added this lemma (TODO name, obviously)
@[ext]
lemma finiteSubsetSpace_eq_of_finiteSubset_eq
    {k : ℕ} {X : Type*}
    (Λ Λ' : FiniteSubsetSpace k X)
    (h : Λ.finiteSubset = Λ'.finiteSubset) :
    Λ = Λ' := by
  cases Λ
  cases Λ'
  congr

-- 20.12. added this lemma
@[simp]
lemma finiteSubsetSpace_eq_iff_finiteSubset_eq
    {k : ℕ} {X : Type*}
    (Λ Λ' : FiniteSubsetSpace k X) :
    Λ = Λ' ↔ Λ.finiteSubset = Λ'.finiteSubset := by
  constructor
  · intro h
    congr
  · intro h
    ext y
    rw [h]

#click_suggestions

/-
-- 21.12.
lemma k_pos_of_finiteSubsetSpace_pos_k
    {k : ℕ} {X : Type*}
    (Λ : FiniteSubsetSpace k X) :
    0 < k := by
  by_contra hk
  replace hk : k = 0 := by exact Nat.eq_zero_of_not_pos hk
  let s := Λ.finiteSubset
  have h₁ : s.Nonempty := Λ.nonempty
  have h₂ : s.card ≤ k := Λ.card_le
  rw [hk] at h₂
  rw [← Finset.card_pos] at h₁
  lia
-/

-- 23.12.
-- not @simp because junk?
lemma finiteSubsetSpace_eq_singleton_empty_of_k_eq_0
    {k : ℕ} {X : Type*}
    (hk : k = 0)
    (Λ : FiniteSubsetSpace k X) :
    Λ.finiteSubset = Finset.empty := by
  have h := Λ.card_le
  simp [hk] at h
  exact h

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
    --have hk := k_pos_of_finiteSubsetSpace_pos_k
    intro hk
    simp [Fin.pos_iff_nonempty.mp hk]
  card_le := by
    exact Finset.card_image_le.trans (by simp)


-- 20.12. added this lemma (TODO name, obviously)
@[simp]
lemma Q_def
    {k : ℕ} {X: Type*}
    [DecidableEq X]
    {x : Fin k → X} :
    (Q x).finiteSubset = Finset.univ.image x := by
  rfl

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
    -- found this method which is a lot better in my opinion (20.12.)
    -- AI suggested embeddings as a better option
    let s : Type _ := Λ.finiteSubset
    have s_fintype : Fintype s := Λ.finiteSubset.fintypeCoeSort
    have h_s_card : Fintype.card s ≤ k := by
      simpa [s] using Λ.card_le
    have emb : s ↪ Fin k :=
      (Fintype.equivFin s).toEmbedding.trans (Fin.castLEEmb h_s_card)
    have hs : Nonempty s := by
      simpa only [s, Finset.nonempty_coe_sort] using Λ.nonempty hk
    let x₀ := hs.some
    let x : Fin k → X := fun i ↦
      if h : ∃ y : s, emb y = i then
        h.choose
      else
        x₀
    use x
    ext y
    constructor
    · intro hy
      simp at hy
      obtain ⟨i, hxiy⟩ := hy
      rw [← hxiy]
      simp [x]
      rw [dite_mem]
      constructor <;> simp
    · intro hy
      simp
      let ys : s := ⟨y, hy⟩
      use emb ys
      simp [x]
      rfl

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
    simp [hy, hk]

    /-intro Λ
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
    #check Nat.add_sub_of_le
    have hxlk : x_list.length = k := by
      calc x_list.length
        _ = x_list_short.length + x_rest.length := List.length_append
        _ = x_list_short.length + (k - x_list_short.length) := by
          unfold x_rest
          rw [List.length_replicate]
        _ = k := Nat.add_sub_of_le (by rw [h_x_ls_l]; exact Λ.card_le)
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
          obtain hrs | hr := List.mem_append.mp h2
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
    simp [Q, hIm]-/

-- 17.11.

end Def1

-- TODO: name
instance topFSS
  {k : ℕ} {X : Type*} [TopologicalSpace X] [DecidableEq X] :
  TopologicalSpace (FiniteSubsetSpace k X) :=
  TopologicalSpace.coinduced Q inferInstance

#check topFSS

  #click_suggestions

-- 21.12.
lemma Q_open
    {k : ℕ} {X: Type*} [TopologicalSpace X] [DecidableEq X] :
    IsOpenMap (@Q k X _) := by
  --unfold IsOpenMap
  intro U hU
  rw [isOpen_coinduced, isOpen_pi_iff']
  intro x hx

  rw [isOpen_pi_iff'] at hU
  simp at hx
  obtain ⟨x', hx', hxx'⟩ := hx
  specialize hU x' hx'
  obtain ⟨u, hU₁, hU₂⟩ := hU

  let i_perm_ex := fun i ↦ by
    let xi := x i
    have h₁ : xi ∈ Finset.image x Finset.univ := by simp [xi]
    rw [← hxx'] at h₁
    simp at h₁
    exact h₁

  use fun i ↦ u (i_perm_ex i).choose

  constructor
  · intro i
    constructor
    · exact hU₁ _ |>.1
    · have h₁ := (i_perm_ex i).choose_spec
      have h₂ := hU₁ (i_perm_ex i).choose |>.2
      rwa [h₁] at h₂
  · rw [Set.subset_def]
    intro y hy
    rw [Set.mem_univ_pi] at hy
    simp at hy ⊢
    use y
    constructor
    · rw [Set.subset_def] at hU₂
      specialize hU₂ sorry
      rw [Set.mem_univ_pi] at hU₂
      sorry
    · rfl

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
    (k : ℕ) (X : Type*) :
    X → FiniteSubsetSpace k X :=
  fun x ↦ {
    finiteSubset := if 0 < k then {x} else Finset.empty
    nonempty := by
      intro hk
      simp [hk]
    card_le := by
      by_cases hk : 0 < k-- <;> simp [hk]
      · simp [hk]
        exact Nat.one_le_of_lt hk
      · simp [hk]
        exact Nat.le_of_ble_eq_true rfl -- ??? (by exact?)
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
    card_le := Finset.card_image_le.trans Λ.card_le
  }

-- 20.12. added these 2 lemmas
@[simp]
lemma canonicalMap_def
    {X: Type*} {k : ℕ}
    {x : X}
    (hk : 0 < k) :
    (canonicalMap k X x).finiteSubset = {x} := by
  have h_def : (canonicalMap k X x).finiteSubset = if 0 < k then {x} else Finset.empty := by rfl
  simp [h_def, hk]

@[simp]
lemma inducedMap_def
    {X Y : Type*} [DecidableEq Y]
    {k : ℕ} {f : X → Y}
    {Λ : FiniteSubsetSpace k X} :
    (inducedMap k f Λ).finiteSubset = Λ.finiteSubset.image f := by
  rfl

-- TODO: they are continuous if induced by continuous

-- 18.11.

--open Classical

#click_suggestions

-- This: 17.12.
lemma canonicalContinuous
    {X : Type*} [DecidableEq X] [TopologicalSpace X]
    (k : ℕ) :
    Continuous (canonicalMap k X) := by
  --unfold canonicalMap
  by_cases hk : 0 < k
  · --simp [hk]
    sorry
  · --simp [hk]
    sorry

-- TODO: Name, type
lemma continuous_induces_continuous
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {f : X → Y}
    (hf : Continuous f) :
    Continuous (inducedMap k f) := by
  /-
  AI feedback:

  A more general suggestion: Look into the universal property of TopologicalSpace.coinduced.

  The topology on your FiniteSubsetSpace is defined using coinduced Q. Consequently, there should be a way to express continuity of a function out of this space directly through the continuity of its composition with Q.

  That is the right abstraction to use here.

  (implemented this suggestion here (continuous_coinduced_dom))
  -/
  let expf := inducedMap k f

  apply continuous_coinduced_dom.mpr
  let fk : (Fin k → X) → (Fin k → Y) := fun x ↦ f ∘ x
  have hfk : Continuous fk := by
    exact Pi.continuous_postcomp hf
  have hQf : Q ∘ fk = expf ∘ Q := by
    ext x
    simp [expf, fk]
  rw [← hQf]
  exact continuous_coinduced_rng.comp  hfk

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

-- also 20.12.
@[simp]
lemma exp_hom_def
    {k : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq X] [DecidableEq Y]
    {f : C(X, Y)}
    {Λ : FiniteSubsetSpace k X} :
    exp_hom k f Λ = inducedMap k f Λ := by
  rfl

-- pop 20.11.

open Classical in -- needed for synthesizing "DecidableEq"
noncomputable def exp_functor (k : ℕ) : TopCat ⥤ TopCat where
  obj X := exp_obj k X
  map f := TopCat.ofHom (exp_hom k f.hom)
  map_id X := by
    ext Λ : 1
    simp [exp_hom, inducedMap]
    congr
  map_comp f g := by
    ext Λ : 1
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
    --[TopologicalSpace X] [TopologicalSpace Y]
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

-- also 20.12.
@[simp]
lemma exp_homotopy_fun_def
    {X Y : Type*} [DecidableEq Y]
    {k : ℕ} {H : unitInterval × X → Y}
    {tΛ : unitInterval × FiniteSubsetSpace k X} :
    (exp_homotopy_fun k H tΛ).finiteSubset = tΛ.2.finiteSubset.image (H.curry tΛ.1) := by
  rfl

#click_suggestions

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
    simp
    ext
    simp
  map_one_left := by
    intro Λ
    simp
    ext
    simp
  continuous_toFun := by
    -- TODO: continuous_coinduced_... defines its own topology!!

    -- TODO: shorthands for these functions? also for the other proof
    let H' := exp_homotopy_fun k H
    let Hk : (Fin k → (unitInterval × X)) → (Fin k → Y) := fun tx ↦ H ∘ tx
    have cont_Hk : Continuous Hk := by
      unfold Hk
      apply Pi.continuous_postcomp
      exact H.continuous
    let id_times_Q : (unitInterval × (Fin k → X)) → (unitInterval × FiniteSubsetSpace k X) :=
      fun tx ↦ (tx.1, Q (tx.2))
    --have cont_id_times_Q : Continuous id_times_Q := by
    --  refine continuous_fst.prodMk ?_
    --  sorry

    #check Equiv.arrowProdEquivProdArrow
    have iso' := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ X) (fun _ ↦ unitInterval)
    --#check Equiv.continuous_iff

    let iso : ((Fin k → unitInterval) × (Fin k → X)) → (Fin k → (unitInterval × X)) :=
      fun tx i ↦ (tx.1 i, tx.2 i)
      --fun tx ↦ Equiv.arrowProdEquivProdArrow.symm tx.1 tx.2
    have cont_iso : Continuous iso := by
      unfold iso
      rw [continuous_pi_iff]
      intro i
      rw [continuous_prodMk]
      have h1 : ∀ i : Fin k, Continuous fun tx :
          ((Fin k → unitInterval) × (Fin k → X)) ↦ tx.1 i := by
        rw [← continuous_pi_iff]
        exact continuous_fst
      have h2 : ∀ i : Fin k, Continuous fun tx :
          ((Fin k → unitInterval) × (Fin k → X)) ↦ tx.2 i := by
        rw [← continuous_pi_iff]
        exact continuous_snd
      exact ⟨h1 i, h2 i⟩
    let ids : (unitInterval × (Fin k → X)) → ((Fin k → unitInterval) × (Fin k → X)) :=
      fun tx ↦ (fun _ ↦ tx.1, fun i ↦ tx.2 i)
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
      simp [Hk, iso, ids, H', id_times_Q]
      /- all unneccessary due to the added simp and ext lemmas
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
        simpa using hi-/
    /-rw [continuous_def]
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
    sorry-/

    -- want to use the following, but no proof that it is actually the coinduced topology
    have h_top_eq :
        (TopologicalSpace.coinduced id_times_Q inferInstance) = instTopologicalSpaceProd := by
      ext U
      rw [show
          @IsOpen (↑unitInterval × FiniteSubsetSpace k X)
              (TopologicalSpace.coinduced id_times_Q inferInstance) U =
            IsOpen (id_times_Q ⁻¹' U)
          by rfl,
        isOpen_prod_iff, isOpen_prod_iff]
      constructor
      · intro h t Λ htΛ
        obtain ⟨x, hx⟩ := Q_surjective Λ
        specialize h t x (by simpa [id_times_Q, hx])
        obtain ⟨u, v, hu, hv, htu, hxv, huv⟩ := h
        use u, Q '' v, hu, (by
          apply Q_open
          exact hv
        ), htu
        use (by simp only [Set.mem_image]; use x, hxv)
        rw [Set.prod_subset_iff]
        intro a ha b hb
        have hb' := hb
        rw [Set.mem_image] at hb'
        obtain ⟨c, hcv, hcb⟩ := hb'
        rw [Set.prod_sub_preimage_iff] at huv
        specialize huv a c ha hcv
        simp [id_times_Q, hcb] at huv
        assumption
      · intro h t x htx
        specialize h t (Q x) (by simp [id_times_Q] at htx; assumption)
        obtain ⟨u, v, hu, hv, htu, hΛv, huv⟩ := h
        use u, (Q ⁻¹' v), hu, (by
          rw [← isOpen_coinduced]
          exact hv
        ), htu, (by trivial)
        rw [Set.prod_sub_preimage_iff]
        intro a b ha hb
        simp [id_times_Q]
        rw [Set.prod_subset_iff] at huv
        specialize huv a ha (Q b) <| Set.mem_preimage.mp hb
        assumption
    rw [← h_top_eq]
    apply continuous_coinduced_dom.mpr
    rw [comm_rect]
    exact continuous_coinduced_rng.comp (cont_Hk.comp (cont_iso.comp cont_ids))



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

#check t2_iff_nhds
--#check disjoint_nhds

lemma lemma1
    {X : Type*} [TopologicalSpace X] [hX : T2Space X] [DecidableEq X]
    {k : ℕ}
    (S T : FiniteSubsetSpace k X)
    (Sx Tx : Fin k → X)
    (hSx : Q Sx = S)
    (hTx : Q Tx = T)
    (h_ex_S : ∃ i, Sx i ∉ T.finiteSubset) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ S ∈ u ∧ T ∈ v ∧ Disjoint u v := by
  simp at hSx hTx

  choose is his using h_ex_S
  let s : X := Sx is
  have hs : s ∈ S.finiteSubset := by
    rw [← hSx]
    simp [s]

  have hsT : s ∉ T.finiteSubset := his
  have UVi_prop : ∀ i : Fin k,
      ∃ Ui Vi,
      IsOpen Ui ∧ IsOpen Vi ∧ s ∈ Ui ∧ (Tx i) ∈ Vi ∧ Disjoint Ui Vi := by
    intro i
    let ti := Tx i
    have hst : s ≠ ti := by
      by_contra hst
      rw [hst] at hsT
      rw [← hTx, ← imp_false] at hsT
      have hsT' : Tx i ∈ Finset.image Tx Finset.univ := by
        rw [Finset.mem_image]
        use i, by simp
      exact hsT hsT'
    exact hX.t2 hst

  choose U_of V_of hU hV hsU htV hUV using UVi_prop

  let U := ⋂ i : Fin k, U_of i
  let V := ⋃ i : Fin k, V_of i
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact hU i
  have hV : IsOpen V := by
    apply isOpen_iUnion
    intro i
    exact hV i
  have hsU : s ∈ U := by
    rw [Set.mem_iInter]
    intro i
    exact hsU i
  have htV (i : Fin k) : (Tx i) ∈ V := by
    rw [Set.mem_iUnion]
    use i
    exact htV i
  have hUV : Disjoint U V := by
    rw [Set.disjoint_iUnion_right]
    intro i p hp hp'
    rw [Set.subset_iInter_iff] at hp
    specialize hp i
    have h_disj := hUV i
    exact h_disj hp hp'

  let U_times_X_pow : Set (Fin k → X) := {x | x is ∈ U}
  let V_pow : Set (Fin k → X) := {x | ∀ i, x i ∈ V}
  let QU := Q '' U_times_X_pow
  let QV := Q '' V_pow
  use QU, QV
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Q_open
    rw [isOpen_pi_iff']
    intro x hx
    simp [U_times_X_pow] at hx
    use fun i ↦ if i = is then U else Set.univ
    constructor
    · intro i
      constructor
      · by_cases hi : i = is
        · simp [hi]
          exact hU
        · simp [hi]
      · by_cases hi : i = is
        · simp [hi]
          exact hx
        · simp [hi]
    · rw [Set.subset_ofPred]
      simp
  · apply Q_open
    rw [isOpen_pi_iff']
    intro x hx
    simp [V_pow] at hx
    use fun i ↦ V
    constructor
    · intro i
      exact ⟨hV, hx i⟩
    · rw [Set.subset_ofPred]
      simp
  · simp [QU]
    use Sx
    constructor
    · simp [U_times_X_pow]
      exact hsU
    · exact hSx
  · simp [QV]
    use Tx
    constructor
    · simp [V_pow]
      exact htV
    · exact hTx
  · simp [QU, QV]
    apply Set.disjoint_image_image
    intro x hx y hy
    simp [U_times_X_pow] at hx
    simp [V_pow] at hy
    intro hxy
    simp at hxy
    rw [Finset.ext_iff] at hxy
    specialize hxy (x is)
    replace hxy := hxy.mp
    specialize hxy <| by
      rw [Finset.mem_image]
      use is
      exact ⟨by simp, rfl⟩
    rw [Finset.mem_image] at hxy
    obtain ⟨i, _, hxy⟩ := hxy
    rw [← hxy] at hx
    specialize hy i
    have h_contra := hUV
    rw [Set.disjoint_left] at h_contra
    specialize h_contra hx
    contradiction

theorem fss_hausdorff
    {X : Type*} [TopologicalSpace X] [DecidableEq X]
    {k : ℕ}
    (hX : T2Space X) : T2Space (FiniteSubsetSpace k X) where
      t2 := by
        by_cases hk : 0 < k
        · intro S T hST

          choose Sx hSx using Q_surjective S
          choose Tx hTx using Q_surjective T

          by_cases h_ex_S : ∃ i : Fin k, Sx i ∉ T.finiteSubset
          · exact lemma1 S T Sx Tx hSx hTx h_ex_S
          · have h_ex_T : ∃ i : Fin k, Tx i ∉ S.finiteSubset := by
              push Not at h_ex_S
              by_contra! h_ex_T
              have h₁ : Finset.image Tx Finset.univ ⊆ S.finiteSubset := by
                rw [Finset.image_subset_iff]
                intro i _
                exact h_ex_T i
              have h₂ : Finset.image Sx Finset.univ ⊆ T.finiteSubset := by
                rw [Finset.image_subset_iff]
                intro i _
                exact h_ex_S i
              simp at hSx hTx
              rw [hTx] at h₁
              rw [hSx] at h₂
              have S_eq_T : S = T := by
                simp
                exact Finset.Subset.antisymm h₂ h₁
              contradiction
            have h := lemma1 T S Tx Sx hTx hSx h_ex_T
            obtain ⟨u, v, hu, hv, hTu, hSv, huv⟩ := h
            exact ⟨v, u, hv, hu, hSv, hTu, huv.symm⟩
        · simp at hk
          intro S T hST
          have hS := finiteSubsetSpace_eq_singleton_empty_of_k_eq_0 hk S
          have hT := finiteSubsetSpace_eq_singleton_empty_of_k_eq_0 hk T
          have hST' : S = T := by
            simp
            rw [hS, hT]
          contradiction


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

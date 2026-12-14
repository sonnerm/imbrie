import imbrie.QPD8bLater
import imbrie.QPS2IStep

/-! # QPS2JLoc · localized conjugation from the cell structure of the step (residual (3b))

`QA_ROADMAP.md` item S2; log `QP_S2J_log.md` §4. Residual (3b) of `QP_S2I_log.md` §5: `QPS2.LocConjB` (the
conjugation of a record reads only the rotations of the births in `B`).

The step's total rotation is the product over the new cells `Tall = ∏_{c′} T_{c′}` (`QUP5.tall_val`), each
`T_{c′}` the rotation of the birth whose cell is `c′` (or `1`). Split the cells into a NEAR set `N` and the
rest:

* `ofFn_prod_split`: if every far factor commutes with every near factor, `∏ g = (∏ near) · (∏ far)`;
* **`locConjB_of_comm`**: if the far cell rotations commute with the record `F` (both runs: `F′` with the
  moved run's rotations) and with the near cell rotations, then `LocConjB` holds with the majorant
  `M ≥ ‖F‖` and the birth set `bOf N` (the births whose cell is near). This is `QPS2.conj_split` with
  `A = ∏ near`, `B = ∏ far`, and `‖A′ − A‖ ≤ Σ_{c′ ∈ N} ‖T′_{c′} − T_{c′}‖ ≤ Σ_{k ∈ bOf N} ‖t′_k − t_k‖`.
* `locConjB_of_supp`: the commutations from supports. If every cell rotation of either run is supported
  on its cell's sites, the cells' sites are pairwise disjoint, and `F`, `F′` are supported on a set `S`
  missing the sites of every far cell, all four commutation hypotheses hold. With `N` = the cells meeting
  `S` this is the residual's support form; the remaining inputs are the support of the birth rotations in
  their cells (named) and the record supports (named; PZ/zone support lemmas). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1ZDefs I1RLDefs I1QNat I1OpStep I1RPVal QUNear QUNv

variable {L : ℕ}

/-! ## 1. Splitting a product of commuting factors -/

theorem ofFn_prod_split {L : ℕ} : ∀ {n : ℕ} (g h f : Fin n → Op L), (∀ j, g j = h j * f j) →
    (∀ i j, Commute (f i) (h j)) →
      (List.ofFn g).prod = (List.ofFn h).prod * (List.ofFn f).prod
  | 0, _, _, _, _, _ => by simp
  | n + 1, g, h, f, hg, hc => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_cons,
      ofFn_prod_split (fun i => g i.succ) (fun i => h i.succ) (fun i => f i.succ) (fun j => hg j.succ)
        (fun i j => hc i.succ j.succ), hg 0]
    have hcomm : Commute (f 0) (List.ofFn fun i : Fin n => h i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        exact hc 0 j.succ
    calc h 0 * f 0 * ((List.ofFn fun i : Fin n => h i.succ).prod * (List.ofFn fun i : Fin n => f i.succ).prod)
        = h 0 * (f 0 * (List.ofFn fun i : Fin n => h i.succ).prod) *
            (List.ofFn fun i : Fin n => f i.succ).prod := by simp only [mul_assoc]
      _ = h 0 * ((List.ofFn fun i : Fin n => h i.succ).prod * f 0) *
            (List.ofFn fun i : Fin n => f i.succ).prod := by rw [hcomm.eq]
      _ = _ := by simp only [mul_assoc]

theorem ofFn_prod_mem {L : ℕ} : ∀ {n : ℕ} (g : Fin n → Op L), (∀ j, g j ∈ unitaryGroup (Config L) ℂ) →
    (List.ofFn g).prod ∈ unitaryGroup (Config L) ℂ
  | 0, _, _ => by simp
  | n + 1, g, hg => by
    rw [List.ofFn_succ, List.prod_cons]
    exact Submonoid.mul_mem _ (hg 0) (ofFn_prod_mem (fun i => g i.succ) fun j => hg j.succ)

/-! ## 2. Localized conjugation from commutation -/

section Loc
variable {Z Z' : GState L} {P P' : Params} (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- The births whose cell is in `N`. -/
def bOf (N : Finset (Fin (sPart L R').n)) : Finset (Fin bs.length) :=
  ((univ : Finset (TIx L bs)).filter fun τ => sCell R' bs τ ∈ N).image fun τ => τ.1

/-- The near factor of a cell (`1` off `N`). -/
def nearT (N : Finset (Fin (sPart L R').n)) (s : Fin bs.length → unitaryGroup (Config L) ℂ)
    (j : Fin (sPart L R').n) : Op L :=
  if j ∈ N then ((QUO2aRun.stepStrongT P Z R' bs s).T j : Op L) else 1

/-- The far factor of a cell (`1` on `N`). -/
def farT (N : Finset (Fin (sPart L R').n)) (s : Fin bs.length → unitaryGroup (Config L) ℂ)
    (j : Fin (sPart L R').n) : Op L :=
  if j ∈ N then 1 else ((QUO2aRun.stepStrongT P Z R' bs s).T j : Op L)

/-- The near part moves by the rotations of the near births. -/
theorem near_sub_le (N : Finset (Fin (sPart L R').n)) :
    ‖(List.ofFn (nearT (P := P') (Z := Z') R' bs N t')).prod -
        (List.ofFn (nearT (P := P) (Z := Z) R' bs N t)).prod‖ ≤
      ∑ k ∈ bOf R' bs N, ‖(t' k : Op L) - (t k : Op L)‖ := by
  have hu : ∀ (P0 : Params) (Z0 : GState L) (s : Fin bs.length → unitaryGroup (Config L) ℂ) j,
      ‖nearT (P := P0) (Z := Z0) R' bs N s j‖ ≤ 1 := by
    intro P0 Z0 s j
    unfold nearT
    split_ifs
    · exact QUP5.norm_le_one_of_unitary (Subtype.prop _)
    · exact QUP5.norm_one_le
  refine (QUP5.norm_ofFn_prod_sub_le _ _ (hu P' Z' t') (hu P Z t)).trans ?_
  have h1 : ∀ j, ‖nearT (P := P') (Z := Z') R' bs N t' j - nearT (P := P) (Z := Z) R' bs N t j‖ ≤
      if j ∈ N then ∑ τ ∈ (univ : Finset (TIx L bs)).filter (fun τ => sCell R' bs τ = j),
        ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0 := by
    intro j
    unfold nearT
    by_cases hj : j ∈ N
    · simp only [hj, ↓reduceIte]
      exact QUP5.cellT_sub_le P' Z' R' bs t' t j
    · simp only [hj, ↓reduceIte, sub_self, norm_zero, le_refl]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  have h2 : ∀ j : Fin (sPart L R').n, (if j ∈ N then ∑ τ ∈ (univ : Finset (TIx L bs)).filter
      (fun τ => sCell R' bs τ = j), ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0) =
      ∑ τ ∈ (univ : Finset (TIx L bs)).filter (fun τ => sCell R' bs τ = j),
        (if sCell R' bs τ ∈ N then ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0) := by
    intro j
    have h3 : ∀ τ ∈ (univ : Finset (TIx L bs)).filter (fun τ => sCell R' bs τ = j),
        (if sCell R' bs τ ∈ N then ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0) =
          (if j ∈ N then ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0) := fun τ hτ => by
      rw [(Finset.mem_filter.1 hτ).2]
    rw [Finset.sum_congr rfl h3]
    by_cases hj : j ∈ N
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Finset.sum_const_zero]
  simp only [h2]
  rw [Finset.sum_fiberwise (univ : Finset (TIx L bs)) (sCell R' bs)
    (fun τ => if sCell R' bs τ ∈ N then ‖(t' τ.1 : Op L) - (t τ.1 : Op L)‖ else 0)]
  rw [← Finset.sum_filter, bOf, Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]

/-- **`LocConjB` from commutation** (see the header). -/
theorem locConjB_of_comm (N : Finset (Fin (sPart L R').n)) {F F' : Op L} {M : ℝ} (hM : ‖F‖ ≤ M)
    (hF : ∀ j ∉ N, Commute ((QUO2aRun.stepStrongT P Z R' bs t).T j : Op L) F)
    (hF' : ∀ j ∉ N, Commute ((QUO2aRun.stepStrongT P' Z' R' bs t').T j : Op L) F')
    (hfn : ∀ i ∉ N, ∀ j ∈ N, Commute ((QUO2aRun.stepStrongT P Z R' bs t).T i : Op L)
      ((QUO2aRun.stepStrongT P Z R' bs t).T j : Op L))
    (hfn' : ∀ i ∉ N, ∀ j ∈ N, Commute ((QUO2aRun.stepStrongT P' Z' R' bs t').T i : Op L)
      ((QUO2aRun.stepStrongT P' Z' R' bs t').T j : Op L)) :
    LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' F F' M (bOf R' bs N) := by
  -- the split of a product of cell rotations
  have hsplit : ∀ (P0 : Params) (Z0 : GState L) (s : Fin bs.length → unitaryGroup (Config L) ℂ),
      (∀ i ∉ N, ∀ j ∈ N, Commute ((QUO2aRun.stepStrongT P0 Z0 R' bs s).T i : Op L)
        ((QUO2aRun.stepStrongT P0 Z0 R' bs s).T j : Op L)) →
      ((QUO2aRun.stepDataT P0 Z0 R' bs s).Tall : Op L) =
        (List.ofFn (nearT (P := P0) (Z := Z0) R' bs N s)).prod *
          (List.ofFn (farT (P := P0) (Z := Z0) R' bs N s)).prod := by
    intro P0 Z0 s hc
    rw [QUP5.tall_val]
    refine ofFn_prod_split _ _ _ (fun j => ?_) (fun i j => ?_)
    · unfold nearT farT
      by_cases hj : j ∈ N <;> simp only [hj, ↓reduceIte, mul_one, one_mul]
    · unfold nearT farT
      by_cases hi : i ∈ N
      · simp only [hi, ↓reduceIte]; exact Commute.one_left _
      · by_cases hj : j ∈ N
        · simp only [hi, hj, ↓reduceIte]; exact hc i hi j hj
        · simp only [hj, ↓reduceIte]; exact Commute.one_right _
  have hmem : ∀ (P0 : Params) (Z0 : GState L) (s : Fin bs.length → unitaryGroup (Config L) ℂ),
      (List.ofFn (nearT (P := P0) (Z := Z0) R' bs N s)).prod ∈ unitaryGroup (Config L) ℂ ∧
        (List.ofFn (farT (P := P0) (Z := Z0) R' bs N s)).prod ∈ unitaryGroup (Config L) ℂ := by
    intro P0 Z0 s
    refine ⟨ofFn_prod_mem _ fun j => ?_, ofFn_prod_mem _ fun j => ?_⟩
    · unfold nearT; split_ifs
      · exact Subtype.prop _
      · exact Submonoid.one_mem _
    · unfold farT; split_ifs
      · exact Submonoid.one_mem _
      · exact Subtype.prop _
  have hfar : ∀ (P0 : Params) (Z0 : GState L) (s : Fin bs.length → unitaryGroup (Config L) ℂ) (G : Op L),
      (∀ j ∉ N, Commute ((QUO2aRun.stepStrongT P0 Z0 R' bs s).T j : Op L) G) →
      Commute (List.ofFn (farT (P := P0) (Z := Z0) R' bs N s)).prod G := by
    intro P0 Z0 s G hG
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    unfold farT
    by_cases hj : j ∈ N
    · simp only [hj, ↓reduceIte]; exact Commute.one_left _
    · simp only [hj, ↓reduceIte]; exact hG j hj
  unfold LocConjB
  rw [hsplit P' Z' t' hfn', hsplit P Z t hfn]
  refine (conj_split (hmem P Z t).1 (hmem P' Z' t').1 (hmem P Z t).2 (hmem P' Z' t').2
    (hfar P Z t F hF) (hfar P' Z' t' F' hF')).trans (add_le_add le_rfl ?_)
  have h1 := near_sub_le (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' N
  have h0 : 0 ≤ ‖F‖ := norm_nonneg _
  calc 2 * ‖F‖ * ‖(List.ofFn (nearT (P := P') (Z := Z') R' bs N t')).prod -
        (List.ofFn (nearT (P := P) (Z := Z) R' bs N t)).prod‖
      ≤ 2 * ‖F‖ * ∑ k ∈ bOf R' bs N, ‖(t' k : Op L) - (t k : Op L)‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 2 * M * ∑ k ∈ bOf R' bs N, ‖(t' k : Op L) - (t k : Op L)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-! ## 3. The commutations from supports -/

/-- The cells meeting a set of sites. -/
def nearCells (S : Finset (Fin L)) : Finset (Fin (sPart L R').n) :=
  univ.filter fun j => ¬ Disjoint ((sPart L R').cell j) S

/-- A cell rotation is supported on its cell when every birth rotation is supported on its own cell. -/
theorem cellT_supp (s : Fin bs.length → unitaryGroup (Config L) ℂ)
    (hs : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (s τ.1 : Op L))
    (j : Fin (sPart L R').n) :
    MFI.SupportedOn ((sPart L R').cell j) ((QUO2aRun.stepStrongT P Z R' bs s).T j : Op L) := by
  show MFI.SupportedOn _ (((if h : ∃ τ : TIx L bs, sCell R' bs τ = j then s (Classical.choose h).1 else 1 :
    unitaryGroup (Config L) ℂ)) : Op L)
  split_ifs with h
  · have := hs (Classical.choose h)
    rwa [Classical.choose_spec h] at this
  · exact QPD8b.supp_one _

/-- **`LocConjB` from supports**: birth rotations of both runs supported on their cells, the record and its
partner supported on `S`; the birth set is that of the cells meeting `S`. -/
theorem locConjB_of_supp (S : Finset (Fin L)) {F F' : Op L} {M : ℝ} (hM : ‖F‖ ≤ M)
    (ht : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (t τ.1 : Op L))
    (ht' : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (t' τ.1 : Op L))
    (hF : MFI.SupportedOn S F) (hF' : MFI.SupportedOn S F') :
    LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' F F' M
      (bOf R' bs (nearCells R' S)) := by
  have hfarS : ∀ j ∉ nearCells R' S, Disjoint ((sPart L R').cell j) S := by
    intro j hj
    simpa [nearCells] using hj
  have hne : ∀ i ∉ nearCells R' S, ∀ j ∈ nearCells R' S, i ≠ j := by
    rintro i hi j hj rfl; exact hi hj
  refine locConjB_of_comm R' bs t t' (nearCells R' S) hM (fun j hj => ?_) (fun j hj => ?_)
    (fun i hi j hj => ?_) (fun i hi j hj => ?_)
  · exact BoundedMBL.commute_supported_disjoint (cellT_supp (P := P) (Z := Z) R' bs t ht j) hF (hfarS j hj)
  · exact BoundedMBL.commute_supported_disjoint (cellT_supp (P := P') (Z := Z') R' bs t' ht' j) hF'
      (hfarS j hj)
  · exact BoundedMBL.commute_supported_disjoint (cellT_supp (P := P) (Z := Z) R' bs t ht i)
      (cellT_supp (P := P) (Z := Z) R' bs t ht j) ((sPart L R').cell_disjoint (hne i hi j hj))
  · exact BoundedMBL.commute_supported_disjoint (cellT_supp (P := P') (Z := Z') R' bs t' ht' i)
      (cellT_supp (P := P') (Z := Z') R' bs t' ht' j) ((sPart L R').cell_disjoint (hne i hi j hj))

end Loc

/-! ## 4. The commutation of `res_loc` (residual (3a)) from supports -/

/-- **`res_loc`'s `hc` from supports**: if the capped group shell of `i` is supported on `S i` and every atom
is supported on `Sa j`, the atoms whose support misses `S i` commute with it; so `res_loc` holds with
`Sg i = {j | Sa j meets S i}`. The support of `Aghat` (a sum over accepted shells of capped `shellS`, whose
supports are `QUZ.shellS_suppU`'s `phys (tBook ∪ K)`) is the named input. -/
theorem comm_zero_of_supp {A : Op L} {S : Finset (Fin L)} (hA : MFI.SupportedOn S A) {α : Type*}
    [Fintype α] (a : α → Op L) (Sa : α → Finset (Fin L)) (ha : ∀ j, MFI.SupportedOn (Sa j) (a j)) :
    ∀ j ∉ (univ.filter fun j => ¬ Disjoint (Sa j) S : Finset α), PX.comm A (a j) = 0 := by
  intro j hj
  have hd : Disjoint S (Sa j) := by
    by_contra h
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => h (Disjoint.symm h')⟩)
  unfold PX.comm
  exact sub_eq_zero.2 (BoundedMBL.commute_supported_disjoint hA (ha j) hd).eq

end QPS2

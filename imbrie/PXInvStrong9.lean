import imbrie.PXInvStrong

/-! # PX · T1, strong step: the replay invariant (J9) of `StrongData.out` (spec §4, T4(a))

* `out_S`: the new gate product is `T · S` (the cell unitaries `T_{c′}` commute with the old gates
  of the other new cells, the old gates commute pairwise, (J1), (S1), (S2)).
* `strong_j9_neutral`: (J9) for `s.out` without `Clears` (unassigned pending records stay pending,
  conjugated by `T`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL Matrix ImbrieModel

/-! ## Products of lists -/

section ProdLemmas
variable {M : Type*} [Monoid M]

theorem list_prod_ofFn_mul : ∀ {n : ℕ} (f g : Fin n → M),
    (∀ i j, i < j → Commute (g i) (f j)) →
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, f, g, _ => by simp
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, list_prod_ofFn_mul (fun i => f i.succ) (fun i => g i.succ)
        (fun i j hij => h _ _ (Fin.succ_lt_succ_iff.2 hij))]
    have hc : Commute (g 0) (List.ofFn fun i => f i.succ).prod :=
      Commute.list_prod_right _ _ (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact h _ _ (Fin.succ_pos i))
    simp only [mul_assoc]
    rw [← mul_assoc (g 0), hc.eq, mul_assoc]

theorem perm_flatten_filter {α : Type*} [DecidableEq α] {m : ℕ} (l : List α)
    (p : Fin m → α → Bool) (hp : ∀ a ∈ l, ∃! c, p c a) :
    (List.ofFn fun c => l.filter (p c)).flatten.Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  by_cases ha : a ∈ l
  · obtain ⟨c, hc, hu⟩ := hp a ha
    rw [Finset.sum_eq_single c]
    · exact List.count_filter hc
    · intro b _ hb
      have : ¬ p b a := fun h => hb (hu b h)
      exact List.count_eq_zero_of_not_mem fun h => this (List.mem_filter.1 h).2
    · simp
  · rw [List.count_eq_zero_of_not_mem ha]
    exact Finset.sum_eq_zero fun b _ =>
      List.count_eq_zero_of_not_mem fun h => ha (List.mem_of_mem_filter h)

end ProdLemmas

/-! ## The new gate product -/

namespace StrongData
variable {L : ℕ} {I : Inter L} (s : StrongData I)

theorem oldGates_supp (hI : J1 I.st) (c' : Fin s.part.n) :
    MFI.SupportedOn (s.part.cell c') (s.oldGates c' : Op L) := by
  unfold StrongData.oldGates
  apply list_prod_supported
  intro V hV
  obtain ⟨c, hc1, rfl⟩ := List.mem_map.1 hV
  have hcc' : I.st.part.cell c ⊆ s.part.cell c' := by simpa using (List.mem_filter.1 hc1).2
  exact (hI.gate c).mono hcc'

/-- `∏_{c′} ∏_{c ⊆ c′} S_c = ∏_c S_c`. -/
theorem prod_oldGates (hI : J1 I.st) (hs : IsStrong s) :
    (List.ofFn s.oldGates).prod = I.st.S := by
  have hS : I.st.S = (List.ofFn I.st.gate).prod := by
    unfold State.S BHComponents.gates Partition.parts
    rw [List.map_ofFn]; rfl
  rw [hS]
  unfold StrongData.oldGates
  have e1 : (List.ofFn fun c' => (((List.finRange I.st.part.n).filter fun c =>
        I.st.part.cell c ⊆ s.part.cell c').map I.st.gate).prod).prod =
      ((List.ofFn fun c' => (List.finRange I.st.part.n).filter fun c =>
        decide (I.st.part.cell c ⊆ s.part.cell c')).flatten.map I.st.gate).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    rfl
  rw [e1, List.ofFn_eq_map (f := I.st.gate)]
  have hperm := perm_flatten_filter (List.finRange I.st.part.n)
    (fun c' c => decide (I.st.part.cell c ⊆ s.part.cell c')) (by
      intro c _
      obtain ⟨c', hc'⟩ := hs.coarsen c
      refine ⟨c', by simpa using hc', ?_⟩
      intro c'' hc''
      have hc''' : I.st.part.cell c ⊆ s.part.cell c'' := by simpa using hc''
      by_contra hne
      obtain ⟨x, hx⟩ := I.st.part.cell_nonempty c
      exact Finset.disjoint_left.1 (s.part.cell_disjoint hne) (hc''' hx) (hc' hx))
  refine ((hperm.map I.st.gate).symm.prod_eq' ?_).symm
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp ?_
  intro a b hab
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint (hI.gate a) (hI.gate b)
    (I.st.part.cell_disjoint hab)).eq

/-- **The new gate product is `T · S`.** -/
theorem out_S (hI : J1 I.st) (hs : IsStrong s) : s.out.S = s.Tall * I.st.S := by
  have h1 : s.out.S = (List.ofFn fun c' => s.T c' * s.oldGates c').prod := by
    unfold State.S BHComponents.gates Partition.parts
    rw [List.map_ofFn]; rfl
  have h2 : s.Tall = (List.ofFn s.T).prod := by
    unfold StrongData.Tall BHComponents.gates Partition.parts
    rw [List.map_ofFn]; rfl
  rw [h1, h2, ← s.prod_oldGates hI hs]
  apply list_prod_ofFn_mul
  intro i j hij
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint (s.oldGates_supp hI i) (hs.T_supp j)
    (s.part.cell_disjoint hij.ne)).eq

end StrongData

/-! ## Conjugation and sums -/

section Conj
variable {L : ℕ}

theorem summable_of_norm_op {ι : Type*} {f : ι → Op L} (h : Summable fun i => ‖f i‖) :
    Summable f := h.of_norm

theorem summable_ite_op {ι : Type*} {f : ι → Op L} (h : Summable fun i => ‖f i‖) (r : ι → Prop)
    [DecidablePred r] :
    Summable fun i => if r i then f i else 0 :=
  Summable.of_norm_bounded h fun i => by split_ifs <;> simp

theorem tsum_conj (T : unitaryGroup (Config L) ℂ) {ι : Type*} {f : ι → Op L} (hf : Summable f) :
    ∑' i, (T : Op L) * f i * star (T : Op L) = (T : Op L) * (∑' i, f i) * star (T : Op L) := by
  rw [(hf.mul_left (T : Op L)).tsum_mul_right, hf.tsum_mul_left]

theorem conj_of_commute (T : unitaryGroup (Config L) ℂ) {a : Op L} (h : Commute (T : Op L) a) :
    (T : Op L) * a * star (T : Op L) = a := by
  rw [h.eq, mul_assoc, mul_star_unitary, mul_one]

end Conj

namespace StrongData
variable {L : ℕ} {I : Inter L} (s : StrongData I)

theorem out_work (hI : J1 I.st) (hs : IsStrong s) (H : Op L) :
    s.out.work H = (s.Tall : Op L) * I.st.work H * star (s.Tall : Op L) := by
  unfold State.work State.frame Imbrie.inEigenbasis
  rw [s.out_S hI hs]
  show ((s.Tall * I.st.S * I.st.U : unitaryGroup (Config L) ℂ) : Op L) * H *
      star ((s.Tall * I.st.S * I.st.U : unitaryGroup (Config L) ℂ) : Op L) = _
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- `D = D_unassigned + Σ_τ (atoms assigned to τ)`. -/
theorem D_split : I.st.D = (∑ j : {j // s.asgA j = none}, (I.st.atom j.1).op) +
    ∑ τ, ∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).op := by
  have e1 : ∑ j : {j // s.asgA j = none}, (I.st.atom j.1).op =
      ∑ j, if s.asgA j = none then (I.st.atom j).op else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun j => s.asgA j = none) (univ.filter fun j => s.asgA j = none)
      (fun j => by simp) (fun j => (I.st.atom j).op)).symm
  have e2 : ∀ τ, ∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).op =
      ∑ j, if s.asgA j = some τ then (I.st.atom j).op else 0 := fun τ => by
    rw [Finset.sum_filter]
  rw [e1, Finset.sum_congr rfl fun τ _ => e2 τ, Finset.sum_comm, ← Finset.sum_add_distrib]
  unfold State.D
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : s.asgA j with
  | none => simp
  | some τ0 =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
    rw [Finset.sum_ite_eq]; simp

/-- `Σ_q g_q = Σ_{q unassigned} g_q + Σ_τ (pending records assigned to τ)`. -/
theorem pend_split (h : Summable fun q => ‖(I.st.pend.entry q).op‖) :
    ∑' q, (I.st.pend.entry q).op = (∑' q : {q // s.asgQ q = none}, (I.st.pend.entry q.1).op) +
      ∑ τ, ∑' q, if s.asgQ q = some τ then (I.st.pend.entry q).op else 0 := by
  have e1 : ∑' q : {q // s.asgQ q = none}, (I.st.pend.entry q.1).op =
      ∑' q, if s.asgQ q = none then (I.st.pend.entry q).op else 0 :=
    (_root_.tsum_subtype {q | s.asgQ q = none} fun q => (I.st.pend.entry q).op).trans
      (tsum_congr fun q => by simp [Set.indicator_apply])
  have hsplit : ∀ q, (I.st.pend.entry q).op =
      (if s.asgQ q = none then (I.st.pend.entry q).op else 0) +
      ∑ τ, if s.asgQ q = some τ then (I.st.pend.entry q).op else 0 := by
    intro q
    cases hq : s.asgQ q with
    | none => simp
    | some τ0 =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
      rw [Finset.sum_ite_eq]; simp
  have h0 : Summable fun q => if s.asgQ q = none then (I.st.pend.entry q).op else 0 :=
    summable_ite_op h _
  have hτ : ∀ τ ∈ (univ : Finset s.tIdx),
      Summable fun q => if s.asgQ q = some τ then (I.st.pend.entry q).op else 0 :=
    fun τ _ => summable_ite_op h _
  have h1 : Summable fun q => ∑ τ, if s.asgQ q = some τ then (I.st.pend.entry q).op else 0 :=
    summable_sum hτ
  rw [e1, tsum_congr hsplit, h0.tsum_add h1, Summable.tsum_finsetSum hτ]

end StrongData

/-! ## (J9) -/

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T1SN
variable {I : Inter L} (s : StrongData I) (hP : P.Valid) (hI : InterWF P ω o I)
  (hs : IsStrong s)
include hP hI hs

/-- **(J9) without `Clears`**: pending records that are not assigned stay pending (conjugated by
`T`, rebooked); (J9)'s pending sum runs over them. -/
theorem strong_j9_neutral : J9 P ω o s.out := by
  have hf : Summable fun i => (I.st.ord.entry i).op := summable_of_norm_op hI.j9.sum_ord
  have hgn := hI.j9.sum_pend
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (j | τ)
    · exact hI.j9.diag j.1
    · exact hs.diag τ
  · exact hI.j9.sum_ord.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_unitary_conj s.Tall _)
  · exact (hgn.subtype _).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => norm_unitary_conj s.Tall _)
  · rw [s.out_work hI.j1 hs, hI.j9.replay, s.D_split, s.pend_split hgn]
    have hD' : s.out.D = (∑ j : {j // s.asgA j = none}, (I.st.atom j.1).op) +
        ∑ τ, s.Ftab τ := by
      unfold State.D
      exact Fintype.sum_sum_type _
    have hO : ∑' i, (s.out.ord.entry i).op =
        (s.Tall : Op L) * (∑' i, (I.st.ord.entry i).op) * star (s.Tall : Op L) :=
      tsum_conj s.Tall hf
    have hQ : ∑' q, (s.out.pend.entry q).op =
        (s.Tall : Op L) * (∑' q : {q // s.asgQ q = none}, (I.st.pend.entry q.1).op) *
          star (s.Tall : Op L) :=
      tsum_conj s.Tall (summable_of_norm_op (hgn.subtype _))
    have hDun : ∑ j : {j // s.asgA j = none},
        (s.Tall : Op L) * (I.st.atom j.1).op * star (s.Tall : Op L) =
        ∑ j : {j // s.asgA j = none}, (I.st.atom j.1).op :=
      Finset.sum_congr rfl fun j _ => conj_of_commute s.Tall (hs.comm j.1 j.2)
    rw [hD', hO, hQ]
    unfold StrongData.Ftab StrongData.Atab
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hDun]
    abel

end T1SN

end PX

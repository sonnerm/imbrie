import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUT1Ref · the Type I row value without a principal, on the new rows (`QPRLK`): M3 for `Ft := Fe`

Round QA (against upstream `5f35a51`), prefix `QUT1`. Log: `QUT1_log.md`. Target: the field `dr`
(`QPRLK.DRT1Hyp''`) of `QXFinal3.Remaining3`; DR2's row data `QPRLK.FreeRowOn`/`CoreRowOn` ask an `Ft`
with `ext : ∀ x ∈ Dr'', Fr'' x = Ft x` (M3 of `QP_DR2_log.md`: "a single function `Ft` on the product
domain equal to `Fr` on the row domain").

`QPRLK.Fr''` is the near-energy difference `𝔈_i(labL u_Q) − 𝔈_i(labL v_Q)` of a chosen principal `i`
of the local run with the key's booking `B` (`0` if there is none). This file proves that on `Dr''` it
is the **principal-free** value

  `Fe(x) = E_ref(labL u_Q) − E_ref(labL v_Q)`  (`E_ref = Weak.eref`, the diagonal of `D = Σ atoms`),

a single formula defined at every input (no choice, no case split):

* `eref_sub_eq_enear_sub` (CC D5 (3), `PN.step3` with only the support clause of `WellFormed`):
  labels equal off the physical sites of `Σ_i` have `𝔈_i(u) − 𝔈_i(v) = E_ref(u) − E_ref(v)` when every
  atom is supported on its booking (`AtomSupp`);
* `atomSupp_startStYm`: the canonical start (any mask, any sample) has `AtomSupp`;
* `labDiff_sub_book`: in a witnessed new row the key's booking `B` contains every site where
  `labL u_Q`, `labL v_Q` differ;
* **`Fr''_eq_Fe`**: on `Dr''`, `Fr'' = Fe` for a witnessed row whose local state has `AtomSupp`;
* **`ext_clock0`**: for keys of the first clock (`jOf F.par e = 0`) this holds with no hypothesis
  (`stL_zero`: the local state is the canonical start).

Gauge: `Fe` is a sum of atom diagonals (gauge invariant, `QP_GAUGE_log.md`); at the first clock no
birth rotation (hence no `Diag.spectral`) enters at all. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT1Def

namespace QUT1Ref
open QPT1Price QPRLT1

/-! ## 1. Near-energy differences are reference-energy differences -/

section PXLevel
variable {L : ℕ}

/-- **Every atom is supported on the physical sites of its booking** (the only clause of
`WellFormed` that `PN.step3` reads: (J0) for bare atoms, (J2) for positive atoms, (J8) for tables). -/
def AtomSupp (X : State L) : Prop :=
  ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op

theorem atomSupp_of_wellFormed {P : Params} {ω : Disorder} {o : ℤ} {X : State L}
    (hX : WellFormed P ω o X) : AtomSupp X :=
  fun j => ShellA.atom_supported hX j

/-- **CC D5 (3)** under `AtomSupp` only: labels equal off the physical sites of `Σ_i` have the
same near-energy difference as reference-energy difference. -/
theorem eref_sub_eq_enear_sub {X : State L} (hs : AtomSupp X) (i : X.ord.idx) {u v : Config L}
    (h : ∀ x ∉ X.part.phys (X.ord.entry i).book, u x = v x) :
    Weak.eref X u - Weak.eref X v = PN.enear X i u - PN.enear X i v := by
  rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)]
  have hfar : ∀ j ∈ Finset.univ.filter
      (fun j => ¬ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
      ((X.atom j).op u u).re = ((X.atom j).op v v).re := by
    intro j hj
    have hdis : Disjoint (X.atom j).book (X.ord.entry i).book := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hj).2
    have hdp := ShellA.disjoint_phys (X := X) hdis
    rw [CrowdedRun.diagonal_reads (hs j) u v fun x hx =>
      h x (Finset.disjoint_left.1 hdp hx)]
  rw [Finset.sum_congr rfl hfar]
  unfold PN.enear PN.near
  ring

/-- **The canonical start with a free mask has `AtomSupp`**, at every sample. -/
theorem atomSupp_startStYm (P : Params) (nm : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) : AtomSupp (FC.startStYm P nm μ ω o L plus) := by
  intro j
  rcases j with b | i
  · exact (bareTerm_supported ω o b).mono (Partition.subset_phys_meeting _ _)
  · have hv := (I1ZSkel.sk_eq_iff.mp (FC.posTermYm_sk P nm μ ω o L i.1)).2.1
    show MFI.SupportedOn ((Partition.single L).phys (SB.buf (I1ZDefs.posRT _ i.1).visit))
      (FC.posTermYm P nm μ ω o L i.1).value
    rw [← hv]
    exact SB.w_support_buf _

end PXLevel

/-! ## 2. The principal-free row value of a new row (`QPRLK`, keys with the principal's booking) -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The state of the local run of the row (T1B part `r` of a new key) at the input `x`, at the
row's clock. -/
abbrev stL (x : coords e → ℝ) : State L := (runL F par' γ L e r x (jOf F.par e)).Y.st

/-- **The principal-free row value** `E_ref(labL u_Q) − E_ref(labL v_Q)` of the local state
(`E_ref = Weak.eref`, the diagonal of the reference `D = Σ atoms`). Defined at every input, with no
choice of a principal. -/
def Fe (x : coords e → ℝ) : ℝ :=
  Weak.eref (stL F par' γ L e r x) (labL r.2.2.1) - Weak.eref (stL F par' γ L e r x) (labL r.2.2.2)

/-- **At the first clock the local state is the canonical start** at the local sample and mask. -/
theorem stL_zero (h0 : jOf F.par e = 0) (x : coords e → ℝ) :
    stL F par' γ L e r x =
      FC.startStYm (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L) := by
  unfold stL
  rw [h0]
  rfl

theorem atomSupp_stL_zero (h0 : jOf F.par e = 0) (x : coords e → ℝ) :
    AtomSupp (stL F par' γ L e r x) := by
  rw [stL_zero F par' γ L e r h0 x]
  exact atomSupp_startStYm _ _ _ _ _ _

end Row

/-! ## 4. The pivot site of a witnessed row -/

section Pivot
variable {L : ℕ}

/-- The 1-indicator label of `labSet e u` agrees with `u` at every site of `Q`. -/
theorem labL_labSet (e : CD.Key) (u : Config L) {y : Fin L} (hy : (y : ℤ) ∈ resBox e) :
    (labL (labSet e u) : Config L) y = u y := by
  have hiff : (y : ℤ) ∈ labSet e u ↔ u y = 1 := by
    simp only [labSet, Finset.mem_filter, hy, true_and]
    constructor
    · rintro ⟨i, hi, hu⟩
      have : i = y := Fin.ext (by exact_mod_cast hi)
      rw [← this]; exact hu
    · intro h; exact ⟨y, rfl, h⟩
  unfold labL
  by_cases h : u y = 1
  · have hm : (y : ℤ) ∈ labSet e u := hiff.2 h
    simp only [hm, ↓reduceIte, h]
  · have hm : (y : ℤ) ∉ labSet e u := fun h' => h (hiff.1 h')
    simp only [hm, ↓reduceIte]
    generalize u y = b at h ⊢
    fin_cases b <;> simp_all

end Pivot

/-! ## 3. The key of a witnessed new row contains the label difference; `Fr'' = Fe` -/

section Key
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''}

/-- **The booking of a witnessed new row contains every site where its labels differ**: the
witness's labels `u, v` differ only on the principal's physical booking, which is the key's `B`,
and `labL (labSet e u)` agrees with `u` on `Q`. -/
theorem labDiff_sub_book (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) (y : Fin L)
    (hy : (labL r.1.2.2.1 : Config L) y ≠ labL r.1.2.2.2 y) : ((y : ℕ) : ℤ) ∈ r.2 := by
  obtain ⟨ω, -, H, μ, -, -, -, j, -, -, -, i, -, -, -, -, hB, u, v, -, hoff, -, hu1, hv1⟩ := hne
  have hyQ : ((y : ℕ) : ℤ) ∈ resBox e := by
    by_contra hQ
    apply hy
    have h1 : ((y : ℕ) : ℤ) ∉ r.1.2.2.1 := fun hm => hQ (by
      rw [← hu1] at hm; exact (Finset.mem_filter.1 hm).1)
    have h2 : ((y : ℕ) : ℤ) ∉ r.1.2.2.2 := fun hm => hQ (by
      rw [← hv1] at hm; exact (Finset.mem_filter.1 hm).1)
    simp only [labL, h1, h2, ↓reduceIte]
  rw [← hu1, ← hv1, labL_labSet e u hyQ, labL_labSet e v hyQ] at hy
  have hyb : y ∈ (runT F par' γ L ω μ H j).Y.st.part.phys
      ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book := by
    by_contra hc
    apply hy
    refine hoff (Partition.cellOf _ y) ?_ y (Partition.mem_cellOf _ y)
    intro hm
    exact hc ((Partition.mem_phys _).2 hm)
  rw [← hB]
  exact Finset.mem_image_of_mem _ hyb

/-- **On `Dr''`, `Fr''` is the principal-free value `Fe`**, for a witnessed row, as soon as the local
state has `AtomSupp`. -/
theorem Fr''_eq_Fe (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ QPRLK.Dr'' F par' γ L e n r) (hs : AtomSupp (stL F par' γ L e r.1 x)) :
    QPRLK.Fr'' F par' γ L e n r x = Fe F par' γ L e r.1 x := by
  obtain ⟨-, i, hi⟩ := hx
  rw [QPRLK.Fr''_eq_dL hi]
  unfold dL Fe
  rw [eref_sub_eq_enear_sub hs i]
  intro y hy
  by_contra hne'
  have hb := labDiff_sub_book hne y hne'
  rw [← hi.2] at hb
  obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp hb
  have : y' = y := QPRLK.cast_inj L heq
  exact hy (this ▸ hy')

/-- **M3 at the first clock**: for a witnessed new row of a key of the first clock, `Fr'' = Fe` on
all of `Dr''` (no hypothesis: the start has `AtomSupp`). So `Ft := Fe`, a single formula defined at
every input, is an admissible `ext`. -/
theorem ext_clock0 (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e = 0) :
    ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, QPRLK.Fr'' F par' γ L e n r x = Fe F par' γ L e r.1 x :=
  fun x hx => Fr''_eq_Fe hne hx (atomSupp_stL_zero F par' γ L e r.1 h0 x)

end Key

end QUT1Ref

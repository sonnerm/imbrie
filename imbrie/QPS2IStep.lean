import imbrie.QUNvRun
import imbrie.QUNvStep
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.QUNearDef

/-! # QPS2IStep · the strong step in column form: frozen injection and localized conjugation (milestone 3)

`QA_ROADMAP.md` item S2; log `QP_S2I_log.md` §3. The step of a clock (`QUO2aRun.stepDataT`, correspondence
`QUNear.stepIsoU`) after the pass and the filter. Skeleton: `QUNv.step_item` (any bounds `κo`, `κp` of the
conjugated records). New here: the COLUMN form, with the source of the columns.

**Where the columns come from.** In the frozen copies (`stZF`, provider `mixProv T (frzProv p) (ownG ρ y)`)
the rotation of a frozen birth `b ∈ T` is the frame `p b` itself, so `‖t′_b − t_b‖ = dist(p′ b, p b) = d_b`
(`frz_rot_dist`): a frozen birth injects `1 · d_b` into column `b` and nothing elsewhere. An in-run birth's
rotation reads the state; with an endpoint bound it is column-linear (`QUNv.rot_of_end`). Both are the
hypothesis `hrot : ‖t′ k − t k‖ ≤ Σ_b ρ b k · d_b`.

**Truth check of the conjugation (the (J6) injection).** `QUNv.step_item_J6` charges every non-fixed record
`q` with `2 M_q ‖T′ − T‖`, and `‖T′ − T‖ ≤ Σ_{all births of the clock} ‖t′ − t‖`. In column form that gives the
column-`b` coefficient `2 M_q ρ_b` to EVERY non-fixed record of the volume, so the sector sum (I3) is
`2 ρ_b Σ_q M_q`: extensive. `global_inj_sector`: with `n` records of majorant `M > 0` the sector is
`2 n M ρ_b`, unbounded in `n`. So (I3) cannot be closed from `step_item_J6` as typed. What fits:
**`LocConj`** — the conjugation of a record reads only the rotations of the births in a set `B q` (those
whose cells meet it): `‖T′F′T′* − TFT*‖ ≤ ‖F′ − F‖ + 2 M_q Σ_{k ∈ B q} ‖t′ k − t k‖`. `conj_split` proves it
from a factorization `T = A·B` with `B` (the far rotations) commuting with the record on both sides and
`‖A′ − A‖ ≤ Σ_{k ∈ B q} ‖t′ k − t k‖`; the locality of the cell rotations (`QLStep.Tall_commute`,
`QUZfSurr.conjL_loc` are of this kind) is the residual (log §5).

* **`step_cols`**: `ItemInv`-type column bounds before the step + `hrot` + `LocConj` give `NearVal` along
  `stepIsoU` with the column bounds: atoms `Σ_b ua_b d_b`; tables `tabB` of those (linear: `tabB_lin`);
  records `Σ_b (u_b + 2 M Σ_{k ∈ B} ρ_b k) d_b`.
* **`step_sector`**: the new record sector of column `b` is the old one plus `2 Σ_k ρ_b k · (Σ_{q : k ∈ B q}
  M_q)`, the pointed count of the records a birth's rotation reaches (finite, volume-free under reach). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1QNat I1OpStep QUNear QUNv

variable {L : ℕ}

/-! ## 1. The sources of the columns -/

/-- **A frozen birth injects exactly its frame distance.** -/
theorem frz_rot_dist (p p' : QUO2aRun.Bix → unitaryGroup (Config L) ℂ) (b : QUO2aRun.Bix)
    (Z Z' : GState L) :
    ‖(QUO2aRun.frzProv p' b.1 b.2 Z' : Op L) - (QUO2aRun.frzProv p b.1 b.2 Z : Op L)‖ =
      @dist (QUO2a.Frm L) _ (p' b) (p b) := by
  show _ = @dist (unitaryGroup (Config L) ℂ) _ (p' b) (p b)
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

/-- …and the frozen copies' providers give exactly the frame on a frozen birth. -/
theorem mix_frz (T : QUO2aRun.Bix → Prop) (p : QUO2aRun.Bix → unitaryGroup (Config L) ℂ)
    (R2 : QUO2aRun.Prov L) (b : QUO2aRun.Bix) (hb : T b) (Z : GState L) :
    QUO2aRun.mixProv T (QUO2aRun.frzProv p) R2 b.1 b.2 Z = p b := by
  simp only [QUO2aRun.mixProv, QUO2aRun.frzProv, show T (b.1, b.2) from hb, ↓reduceIte]

/-- **The extensive sector of the global (J6) injection** (arithmetic): `n` records of majorant `M` each
charged `2 M ρ` in one column sum to `2 n M ρ`. -/
theorem global_inj_sector (n : ℕ) (M ρ : ℝ) :
    ∑ _q : Fin n, 2 * M * ρ = 2 * n * M * ρ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- …which exceeds every fixed sector budget `Bd` once `n > Bd/(2 M ρ)`. -/
theorem global_inj_unbounded {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (Bd : ℝ) :
    ∃ n : ℕ, Bd < ∑ _q : Fin n, 2 * M * ρ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Bd / (2 * M * ρ))
  refine ⟨n, ?_⟩
  rw [global_inj_sector]
  have h : 0 < 2 * M * ρ := by positivity
  rw [div_lt_iff₀ h] at hn
  linarith

/-! ## 2. Localized conjugation -/

/-- **Conjugation reads only the near factor**: `T = A B` with `B` unitary commuting with `F` (and the same
on the other side) gives `‖T′F′T′* − TFT*‖ ≤ ‖F′ − F‖ + 2 ‖F‖ ‖A′ − A‖`. -/
theorem conj_split {A B A' B' F F' : Op L} (hA : A ∈ unitaryGroup (Config L) ℂ)
    (hA' : A' ∈ unitaryGroup (Config L) ℂ) (hB : B ∈ unitaryGroup (Config L) ℂ)
    (hB' : B' ∈ unitaryGroup (Config L) ℂ) (hc : Commute B F) (hc' : Commute B' F') :
    ‖(A' * B') * F' * star (A' * B') - (A * B) * F * star (A * B)‖ ≤ ‖F' - F‖ + 2 * ‖F‖ * ‖A' - A‖ := by
  have hfix : ∀ {B F : Op L}, B ∈ unitaryGroup (Config L) ℂ → Commute B F →
      ∀ A : Op L, (A * B) * F * star (A * B) = A * F * star A := by
    intro B F hB hc A
    rw [star_mul, show A * B * F * (star B * star A) = A * (B * F * star B) * star A by
      simp only [mul_assoc]]
    rw [hc.eq, mul_assoc F B, (Matrix.mem_unitaryGroup_iff.1 hB), mul_one]
  rw [hfix hB hc A, hfix hB' hc' A']
  exact conj_item hA hA' F F'

/-! ## 3. The step in column form -/

section Step
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

/-- **Localized conjugation** (the residual form of (J6)): the conjugated record `F` moves by its own move
and twice its majorant times the motion of the rotations of the births in `B`. -/
def LocConjB (F F' : Op L) (M : ℝ) (B : Finset (Fin bs.length)) : Prop :=
  ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) * F' * star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * F * star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤
    ‖F' - F‖ + 2 * M * ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖

/-- The table bound is linear in the atom and pending inputs and in the rotation distance. -/
theorem tabB_lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (ua : ι → Z.st.aIdx → ℝ)
    (up : ι → Z.st.pend.idx → ℝ) (δ : ι → ℝ) (S : TIx L bs → Finset Z.st.pend.idx) (τ : TIx L bs) :
    tabB P Z R' bs t cn (fun j => ∑ b ∈ cols, ua b j * d b) (fun q => ∑ b ∈ cols, up b q * d b) S
        (∑ b ∈ cols, δ b * d b) τ =
      ∑ b ∈ cols, tabB P Z R' bs t cn (ua b) (up b) S (δ b) τ * d b := by
  unfold tabB asgB
  beta_reduce
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
  · by_cases hc : cn τ = true
    · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

/-- **The step in column form** (see the header). Columns `cols`, distances `d ≥ 0`; inputs: atom and
pending column bounds (`ua`, `upU`), ordinary column bounds `uo`; rotation columns `ρ`; localized conjugation
with majorants `Mo`, `Mp` and birth sets `Bo`, `Bp`. -/
theorem step_cols {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (ua : ι → Z.st.aIdx → ℝ) (uo : ι → Z.st.ord.idx → ℝ) (upU : ι → Z.st.pend.idx → ℝ)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : ι → Fin bs.length → ℝ)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op (Z'.st.pend.entry (epU e hne hne' q)).op
      (Mp q) (Bp q))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ∑ b ∈ cols, ua b j.1 * d b)
        (fun τ => ∑ b ∈ cols, tabB P Z R' bs t cn (ua b) (upU b) S (∑ k, ρ b k) τ * d b) x.1)
      (fun x => Sum.elim (fun i => ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b)
        (fun q => ∑ b ∈ cols, (upU b q.1 + 2 * Mp q.1 * ∑ k ∈ Bp q.1, ρ b k) * d b) x.1)
      (fun s => ∑ b ∈ cols, (upU b s.1.1 + 2 * Mp s.1.1 * ∑ k ∈ Bp s.1.1, ρ b k) * d b) := by
  -- the rotation part of a localized record bound
  have hloc : ∀ (B : Finset (Fin bs.length)) (M : ℝ), 0 ≤ M →
      2 * M * ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (2 * M * ∑ k ∈ B, ρ b k) * d b := by
    intro B M hM
    have h1 : ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (∑ k ∈ B, ρ b k) * d b := by
      refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    calc 2 * M * ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖
        ≤ 2 * M * ∑ b ∈ cols, (∑ k ∈ B, ρ b k) * d b := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hδT : ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ ∑ b ∈ cols, (∑ k, ρ b k) * d b := by
    refine (tall_sub_le2 R' bs t t').trans ?_
    refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
  have hκo : ∀ i, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) * (Z'.st.ord.entry (eoU e i)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.ord.entry i).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤
      ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b := by
    intro i
    refine (hLo i).trans ((add_le_add (hO i) (hloc (Bo i) (Mo i) (hMo i))).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hκp : ∀ q, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) *
        (Z'.st.pend.entry (epU e hne hne' q)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤
      ∑ b ∈ cols, (upU b q + 2 * Mp q * ∑ k ∈ Bp q, ρ b k) * d b := by
    intro q
    refine (hLp q).trans ((add_le_add (hP q) (hloc (Bp q) (Mp q) (hMp q))).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h := step_item hm e hne hne' R' bs t t' cn hA hP hH hH' S hS hδT hκo hκp
  refine ⟨fun x => ?_, h.ord, h.pend⟩
  rcases x with ⟨j | τ, hx⟩
  · exact h.atom ⟨Sum.inl j, hx⟩
  · exact (h.atom ⟨Sum.inr τ, hx⟩).trans
      (le_of_eq (tabB_lin R' bs t cn cols d ua upU (fun b => ∑ k, ρ b k) S τ))

end Step

/-! ## 4. The record sector through the step -/

/-- **The record sector of a column through the step**: the new coefficients `u + 2 M Σ_{k ∈ B} ρ_k` of a set
of records sum to the old sector plus `2 Σ_k ρ_k · (Σ_{q ∈ s, k ∈ B q} M_q)`: each birth's rotation is paid
once per record it reaches (the pointed count of the step). -/
theorem step_sector {ι' : Type*} {n : ℕ} (s : Finset ι') (u M : ι' → ℝ) (B : ι' → Finset (Fin n))
    (ρ : Fin n → ℝ) :
    ∑ q ∈ s, (u q + 2 * M q * ∑ k ∈ B q, ρ k) =
      ∑ q ∈ s, u q + 2 * ∑ k, ρ k * ∑ q ∈ s.filter (fun q => k ∈ B q), M q := by
  rw [Finset.sum_add_distrib]
  congr 1
  have h1 : ∀ q, 2 * M q * ∑ k ∈ B q, ρ k = ∑ k, if k ∈ B q then 2 * (ρ k * M q) else 0 := by
    intro q
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ k, ρ k * ∑ q ∈ s.filter (fun q => k ∈ B q), M q =
      ∑ q ∈ s, if k ∈ B q then ρ k * M q else 0 := by
    intro k
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : k ∈ B q
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, mul_zero]
  simp only [h1, h2]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : k ∈ B q
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

/-- …so if every birth reaches records of total majorant `≤ R` (the pointed reach count), the record sector
grows by at most `2 R Σ_k ρ_k`. -/
theorem step_sector_le {ι' : Type*} {n : ℕ} (s : Finset ι') (u M : ι' → ℝ) (B : ι' → Finset (Fin n))
    (ρ : Fin n → ℝ) (hρ : ∀ k, 0 ≤ ρ k) {R : ℝ}
    (hR : ∀ k, ∑ q ∈ s.filter (fun q => k ∈ B q), M q ≤ R) :
    ∑ q ∈ s, (u q + 2 * M q * ∑ k ∈ B q, ρ k) ≤ ∑ q ∈ s, u q + 2 * R * ∑ k, ρ k := by
  rw [step_sector]
  have : ∑ k, ρ k * ∑ q ∈ s.filter (fun q => k ∈ B q), M q ≤ R * ∑ k, ρ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hR k) (hρ k)
  linarith

end QPS2

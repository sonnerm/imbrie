import imbrie.QUZp2Pass
import imbrie.QULkA
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUZxGate · C6 at EVERY point of the row domain: gate one in the zone from the domain's own test

Block `QUZx` of D2 (`QU_PLAN_COLLAR.md` §4 C6); log `imbrie/QU_ZX_log.md`.

The third clause of the domain `Dr` (`QPRLT1.Dr`) is `BirthTestsIn … (ofBox e x) (maskL e r) (decH r.1) e`:
the gap test `GapOK` of the LOCAL run at `x` at every birth whose box lies in `Q`. With
`I1WAgree.birthGate_one` that is gate one at those births on the local run itself, so NO transfer from the
witness is needed (QULp's `gate_one_loc` transfers the witness's test because it does not assume the
sample in `Dr`). The births whose box leaves `Q` miss every family with QULf's gate margin, by the
witness's guard facts (`B ⊆ S`, `|S| ≤ g_k`), exactly as `QULfGate.gated_miss`.

* `gated_leaves_dom`: on the local run at `x` (rule `F.D L`) with `BirthTestsIn`, a stored gate `≠ 1`
  comes from a birth whose box leaves `Q`;
* **`miss_dom`**: every core of gate `≠ 1` of the local run at `x` misses `Kg k`, every clock;
* **`gateOne_dom`**: `GateOne V` for every `V ⊆ Kg k`, at every `x ∈ Dr` (rule `F.D L`);
  `gateOne_dom''` at `x ∈ Dr''`.

Only the run's own rule `F.D L`: `BirthTestsIn` tests that run. For another rule `D` the gates are those of
another run and nothing in `Dr` tests them. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZx

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **On the local run at a point with the domain's birth tests, a stored gate below one comes from a
birth whose box leaves `Q`.** -/
theorem gated_leaves_dom {x : coords e → ℝ}
    (hx : BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e) (k : ℕ) (B : PP.Iv)
    (hB : ((runL F par' γ L e r x k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt (decH r.1) k', q.2.1 = B ∧
      ¬ (boxS F.bp (F.Pr γ (ofBox e x)) 0 L
        (wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x k')).st.k q.2.2).sites ⊆ resBox e :=
  QULfGate.gated_leaves_gen par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0 _ I1Geom.reg0 (decH r.1)
    (resBox e) (fun k' q hq hsub => I1WAgree.birthGate_one par'.ϑ_one (hx k' q hq hsub)) k B hB

/-- **C6, miss form, at every point with the domain's birth tests**: every core of gate below one of the
local run at `x` (rule `F.D L`) misses `Kg k`, every clock `k`, for a decreasing family `Kg` with QULf's
gate margin. The guard facts are the witness's (`B ⊆ S`, `|S| ≤ g_k`). -/
theorem miss_dom (hW : RowWit F par' γ L e r ω H μ j) {Kg : ℕ → Finset (Fin L)}
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg) {x : coords e → ℝ}
    (hx : BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e) (k : ℕ) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runL F par' γ L e r x k).F (runL F par' γ L e r x k).gt,
      c.2 ≠ 1 → Disjoint c.1 (Kg k) := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨k', hk', q, hq, hqB, hbox⟩ := gated_leaves_dom hx k Pc.iv hne
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hBS : β.B.Sub β.S := (hW.2.1.recs β hβH).BS
  have hlen : β.S.len ≤ QUGSep.gk F.par β.k := QUGSep.glen_wit hW hβH
  have hanti : Kg k ⊆ Kg (k' + 1) := by
    have : ∀ n, Kg (k' + 1 + n) ⊆ Kg (k' + 1) := by
      intro n
      induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih => exact (hg1 _).trans ih
    have e := this (k - (k' + 1))
    rwa [show k' + 1 + (k - (k' + 1)) = k by omega] at e
  rw [Finset.disjoint_left]
  intro y hyB hyK
  apply hbox
  show (boxS F.bp (F.Pr γ (ofBox e x)) 0 L (wPassC par' (WT F par' γ (ofBox e x))
    (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) k')).st.k β.S).sites ⊆ resBox e
  rw [QULfGate.boxS_runT]
  have hyB' : y ∈ RS.clip L β.B := by
    show y ∈ RS.clip L β.B
    simpa [← hqB] using hyB
  have hyS : y ∈ RS.clip L β.S := RS.clip_mono hBS hyB'
  show (boxOf 0 L β.S (QULfGate.boxRad F γ k')).sites ⊆ resBox e
  refine QULfGate.box_sub hyS fun z hz0 hz1 hzy => ?_
  refine hgm k' y (hanti hyK) z hz0 hz1 (le_trans hzy ?_)
  have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk F.par β.k : ℤ) := QUGSep.len_le hlen
  rw [hβk] at h1
  omega

/-- **C6 at every point of `Dr`** (rule `F.D L`): gate one at every zone `V ⊆ Kg k` of the local run at
`x`, every clock `k`. No premise of the joint induction. -/
theorem gateOne_dom (hW : RowWit F par' γ L e r ω H μ j) {Kg : ℕ → Finset (Fin L)}
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg) {x : coords e → ℝ}
    (hx : x ∈ Dr F par' γ L e r) (k : ℕ) {V : Finset (Fin L)} (hV : V ⊆ Kg k) :
    QUZ.GateOne V (QUGCbStmt.runLD F par' γ L e r (F.D L) x k) :=
  QUZ.gateOne_of_miss (miss_dom hW hg1 hgm hx.2.2 k) hV

/-- **C6 at every point of `Dr''`.** -/
theorem gateOne_dom'' {n : ℕ} {r'' : RowKey''} (hW : RowWit F par' γ L e r''.1 ω H μ j)
    {Kg : ℕ → Finset (Fin L)} (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r'') (k : ℕ) {V : Finset (Fin L)} (hV : V ⊆ Kg k) :
    QUZ.GateOne V (QUGCbStmt.runLD F par' γ L e r''.1 (F.D L) x k) :=
  gateOne_dom hW hg1 hgm hx.1 k hV

end Gate

/-! ## At `F3` with QULk's final Type I families (`gdA`) -/

section F3
open QXFinal3

/-- **C6 at `F3` at every point of `Dr`, at QULk's families**: gate one at `KmT … gdA … k` on the local run
at `x` (rule `F.D L`), every clock, every `r0`, `p`, `g` (gate margin `QULk.gateMargin_F3A`). -/
theorem gateOne_dom_F3A (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (r0 : ℕ) (p g : ℕ → ℕ) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3 P q) par' γ L e r) (k : ℕ) :
    QUZ.GateOne (QULk.KmT r0 p g QULk.gdA L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) x k) :=
  gateOne_dom hW (QULk.KgT_succ_sub r0 p g QULk.gdA L e j) (QULk.gateMargin_F3A P q γ r0 p g L e j) hx k
    (QULk.KmT_sub_KgT r0 p g QULk.gdA L e j k)

end F3

end QUZx

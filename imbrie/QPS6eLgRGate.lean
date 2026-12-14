import imbrie.QPS6eLg
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QUO2aRun
import imbrie.QPGhEIso

/-! # QPS6eLgRGate · the gate input `hz` of `QPS6eLg.lg_runF_zeroBad`: truth check and proof (roadmap S6e)

Task 2 (log `QP_S6ELGR_log.md`). The filter changes the gate of a birth only through the pending records it
absorbs (`AsgPend` at `C`) and zeroes. **Refinement**: a zeroed record that was ALREADY zero changes nothing
(`birthGate_zeroBad'`), so only births absorbing a bad NONZERO record need to be off the gate box
(`lg_runF_zeroBad'`, residual `hz'`). That residual is TRUE under three facts at the unfiltered pass state
`Zc = wPassC (runF k')` of the clock, and the guard margin the families already carry:

* (G4) of the clock: the base of an absorbed record lies in `B` (`ClockLocS.G4`, a field of QUGCd's `ClockLoc`);
* `PSuppBase`: the support `pSupp` of every pending record (anchor, booking, base, origin) lies in its base.
  From LR's `MInv` ((P2): anchor in `I_o ⊆ base`; `BB`: booking inside base): `pSuppBase_of_minv`; it is roster
  data, so it passes from the formal run through `SameRoster` (`pSuppBase_of_rIso`);
* the real side's isolation inside `Km k'`: every bad record of `Zc` with `pSupp ⊆ Km k'` and nonempty origin is
  zero (`RealIso`; from `LocEq (Km k') Zr Zc` with `Zr` isolated: `realIso_of_locEq`, i.e.
  `QPGhE.bad_zero_of_locEq`).

Then (`hz_of_margin`): a birth `(C, B, S)` of clock `k'` with `B ⊆ S`, `|S| ≤ g` absorbing a nonzero bad record
`p`: `pSupp p ⊆ base p ⊆ B`; if `B` met a box `K ⊆ Kin` with `Margin Kin (Km k') g`, then `B ⊆ Km k'`, so
`pSupp p ⊆ Km k'` and `p` is zero: contradiction. So the margin needed is QUGSep's guard margin
`Margin (K (k'+1)) (Km k') (gk k')` (QULk's `margin`, any gate depth, so also at `gdB`), with the gate box of a
later clock `k > k'` inside `K (k'+1)`. No new margin `|S| + |base|`: (G4) puts the base inside `B`.

Contents: `birthGate_zeroBad'`, `lg_runF_zeroBad'`, `PSuppBase`, `pSuppBase_of_minv`, `pSuppBase_of_rIso`,
`RealIso`, `realIso_of_locEq`, **`hz_of_margin`**, **`hz_runF`** (the residual `hz'` along the filtered run), and
**`lg_runF_R`** (Lemma G along the filtered run at a `zeroBad` filter with `StInv`, `hz'` discharged). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS6eLgR

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC I1RLDefs QLRun QUO2aRun

variable {L : ℕ}

/-! ## 1. Only nonzero zeroed records move a gate -/

section Gate
variable (W : WPar) (ω : Disorder) (o : ℤ)

/-- **The gate of a birth at a `zeroBad`-filtered state** equals its gate at the unfiltered state if every bad
record it absorbs is already zero (refines `QPS6eLg.birthGate_zeroBad`). -/
theorem birthGate_zeroBad' (bs : List Trip) (Z : GState L) (b : Trip)
    (hno : ∀ q, AsgPend W.P Z b.1 q → QPFRowPend.Bad W.P Z bs q → (Z.st.pend.entry q).op = 0) :
    birthGate W ω o (QPFRowRing.zeroBad W.P bs Z) b = birthGate W ω o Z b := by
  unfold QPFRowRing.zeroBad
  refine QPFRowRing.birthGate_setPend (Z := Z) W ω o _ b fun q hq => ?_
  by_cases h : QPFRowPend.Bad W.P Z bs q
  · simp only [h, ↓reduceIte]
    exact (hno q hq h).symm
  · simp only [h, ↓reduceIte]

end Gate

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`PassC.lg` along the filtered run at a `zeroBad` filter, gate input split by NONZERO absorption**: a birth
that absorbs no nonzero bad record is asked its gate at the unfiltered pass state (`hb'`); a birth that absorbs a
nonzero bad record must be off `K` (`hz'`). (Weaker hypotheses than `QPS6eLg.lg_runF_zeroBad`.) -/
theorem lg_runF_zeroBad' (bs : ℕ → List Trip) (k : ℕ) {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (h : QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k))
    (hb' : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (∀ p, AsgPend W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p →
        QPFRowPend.Bad W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') p →
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.entry
          p).op = 0) →
      (birthGate W ω o (wPassC par W
        (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q).1 ≠ 1 →
        Disjoint (clip L q.2.1) K)
    (hz' : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (∃ p, AsgPend W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p ∧
        QPFRowPend.Bad W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') p ∧
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.entry
          p).op ≠ 0) →
      Disjoint (clip L q.2.1) K)
    (hcl : QLShell.AllClos Km K
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k).Y) :
    LocEq Km (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k))
      (I1JPass.gpassF W.P
        (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k).Y) := by
  refine QPS6eLg.lg_runF_gen par W D ω o Y0 F0 H _ k hKm h (fun k' hk' q hq hne => ?_) hcl
  by_cases ha : ∃ p, AsgPend W.P (wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p ∧
      QPFRowPend.Bad W.P (wPassC par W
        (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') p ∧
      ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.entry
        p).op ≠ 0
  · exact hz' k' hk' q hq ha
  · have hno : ∀ p, AsgPend W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p →
        QPFRowPend.Bad W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') p →
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.entry
          p).op = 0 := by
      intro p h1 h2
      by_contra h3
      exact ha ⟨p, h1, h2, h3⟩
    refine hb' k' hk' q hq hno ?_
    have e := birthGate_zeroBad' W ω o (bs k')
      (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q hno
    rw [← e]
    exact hne

end Run

/-! ## 2. The three facts at the pass state -/

/-- **The support of every pending record lies in (the sites of) its base.** -/
def PSuppBase (Z : GState L) : Prop := ∀ q, pSupp Z q ⊆ Z.st.part.phys (Z.st.pend.entry q).base

/-- `PSuppBase` from (P2) (anchor in `I_o ⊆ base`) and `BB` (booking inside base): the clauses of LR's `MInv`. -/
theorem pSuppBase_of (Z : GState L) (h2 : PW.P2 Z) (hbb : QULfVal.BB Z) : PSuppBase Z := by
  intro q
  unfold pSupp
  refine Finset.insert_subset ((h2.sub q) (h2.anchor q)) (Finset.union_subset (Finset.union_subset
    (Partition.phys_mono _ (hbb q)) le_rfl) (h2.sub q))

theorem pSuppBase_of_minv {P : Params} {g : ℕ} (Z : GState L) (h : LR.MInv P g Z) : PSuppBase Z :=
  pSuppBase_of Z h.p2 h.bb

/-- `PSuppBase` is roster data. -/
theorem pSuppBase_of_rIso {Y Y' : GState L} (e : I1QRel.RIso Y Y') (h : PSuppBase Y') : PSuppBase Y := by
  intro q
  have h1 := h (e.ep q)
  rw [rPSupp e q, (rPendBook e q).2] at h1
  exact h1

/-- **The real side's isolation inside `Km`, read at a state `Zc`**: every bad record of `Zc` lying in `Km`
with a nonempty origin is zero. -/
def RealIso (P : Params) (Zc : GState L) (bs : List Trip) (Km : Finset (Fin L)) : Prop :=
  ∀ q, QPFRowPend.Bad P Zc bs q → pSupp Zc q ⊆ Km → (Zc.ori q).I.Nonempty → (Zc.st.pend.entry q).op = 0

/-- `RealIso` from agreement on `Km` with an isolated state (`QPGhE.bad_zero_of_locEq`). -/
theorem realIso_of_locEq {P P' : Params} {Zr Zc : GState L} {Km : Finset (Fin L)} {bs bs' : List Trip}
    (h : LocEq Km Zr Zc) (hiso : QCIso.IsoAt P Zr bs) (hsub : ∀ b ∈ bs', b ∈ bs) (hb : P'.b = P.b) :
    RealIso P' Zc bs' Km :=
  fun q hq hs hne => QPGhE.bad_zero_of_locEq h hiso hsub hb q hs hne hq

/-! ## 3. The margin argument -/

/-- **`hz'` at one birth.** A birth `b = (C, B, S)` with `B ⊆ S`, `|S| ≤ g`, that absorbs a nonzero bad record
of `Zc`, misses every `K ⊆ Kin` with `Margin Kin Km g`, given (G4) for `b` at `Zc`, `PSuppBase Zc`, nonempty
origins and `RealIso` on `Km`. -/
theorem hz_of_margin {P : Params} {Zc : GState L} {bs : List Trip} {Km Kin K : Finset (Fin L)} {g : ℕ}
    (b : Trip) (hBS : b.2.1.Sub b.2.2) (hlen : b.2.2.len ≤ g)
    (hG4 : ∀ q, AsgPend P Zc b.1 q → Zc.st.part.phys (Zc.st.pend.entry q).base ⊆ clip L b.2.1)
    (hps : PSuppBase Zc) (hori : ∀ q, (Zc.ori q).I.Nonempty) (hreal : RealIso P Zc bs Km)
    (hm : QUGSep.Margin Kin Km g) (hK : K ⊆ Kin)
    (hp : ∃ p, AsgPend P Zc b.1 p ∧ QPFRowPend.Bad P Zc bs p ∧ (Zc.st.pend.entry p).op ≠ 0) :
    Disjoint (clip L b.2.1) K := by
  obtain ⟨p, ha, hbad, hne⟩ := hp
  rw [Finset.disjoint_left]
  intro x hxB hxK
  apply hne
  refine hreal p hbad ?_ (hori p)
  refine (hps p).trans ((hG4 p ha).trans fun y hy => ?_)
  have hl := QUGSep.len_le hlen
  rw [mem_clip] at hxB hy
  obtain ⟨h1, h2⟩ := hBS
  exact hm x (hK hxK) y (by omega) (by omega)

section RunZ
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The residual `hz'` of `lg_runF_zeroBad'` along the filtered run**, from, at every clock `k' < k`: (G4) of the
clock at the unfiltered pass state (the field `G4` of `ClockLocS`), `PSuppBase` and nonempty origins there,
`RealIso` on `Km k'` for the tested list `bs k'`; the history facts `B ⊆ S`, `|S| ≤ g k'` of the births of
clock `k'`; and the guard margin `Margin (Kin k') (Km k') (g k')` with the gate box `K ⊆ Kin k'`. -/
theorem hz_runF (bs : ℕ → List Trip) (k : ℕ) {Km Kin : ℕ → Finset (Fin L)} {K : Finset (Fin L)}
    {g : ℕ → ℕ}
    (hG4 : ∀ k' < k, ∀ (τ : TIx L (birthsAt H k')) (q : (wPassC par W
        (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.idx),
      AsgPend W.P (wPassC par W
        (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (tC τ) q →
      (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.part.phys
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j))
          k')).st.pend.entry q).base ⊆ clip L (tB τ))
    (hps : ∀ k' < k, PSuppBase (wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')))
    (hori : ∀ k' < k, ∀ q, ((wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).ori q).I.Nonempty)
    (hreal : ∀ k' < k, RealIso W.P (wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') (Km k'))
    (hH : ∀ k' < k, ∀ q ∈ birthsAt H k', q.2.1.Sub q.2.2 ∧ q.2.2.len ≤ g k')
    (hm : ∀ k' < k, QUGSep.Margin (Kin k') (Km k') (g k')) (hK : ∀ k' < k, K ⊆ Kin k') :
    ∀ k' < k, ∀ q ∈ birthsAt H k',
      (∃ p, AsgPend W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p ∧
        QPFRowPend.Bad W.P (wPassC par W
          (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) (bs k') p ∧
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.pend.entry
          p).op ≠ 0) →
      Disjoint (clip L q.2.1) K := by
  intro k' hk' q hq hp
  by_cases hne : (clip L q.2.1).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.disjoint_empty_left _
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
  have hne' : (clip L ((birthsAt H k').get i).2.1).Nonempty := by rw [hi]; exact hne
  have hG4q : ∀ p, AsgPend W.P (wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')) q.1 p →
      (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j)) k')).st.part.phys
        ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => QPFRowRing.zeroBad W.P (bs j))
          k')).st.pend.entry p).base ⊆ clip L q.2.1 := by
    intro p hp'
    have eC : tC (L := L) (bs := birthsAt H k') ⟨i, hne'⟩ = q.1 := by unfold tC; rw [hi]
    have eB : tB (L := L) (bs := birthsAt H k') ⟨i, hne'⟩ = q.2.1 := by unfold tB; rw [hi]
    have h := hG4 k' hk' ⟨i, hne'⟩ p (by rw [eC]; exact hp')
    rwa [eB] at h
  exact hz_of_margin q (hH k' hk' q hq).1 (hH k' hk' q hq).2 hG4q (hps k' hk') (hori k' hk')
    (hreal k' hk') (hm k' hk') (hK k' hk') hp

end RunZ

end QPS6eLgR

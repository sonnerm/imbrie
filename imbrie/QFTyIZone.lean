import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFTyIPC
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRM12ZL
import imbrie.QXFinal3

/-! # QFTyIZone · W-A: the zone form of the completed `opIn` at clock `k` from the tests of the clocks `< k`

Log: `imbrie/QF_TYI_Zone_log.md`. New file; nothing existing is edited.

Copies of the all-clock chain `QULfGate.gated_leaves_gen` → `QUZx.gated_leaves_dom` / `QUZx.miss_dom` →
`QRM12ZL.clockOpen_tests` → `QRM12ZL.zc_run_tests` → `QRM12ZL.zone_passD_tests` → `QRM12ZL.opInLoc_zone_tests`
with the all-clock test hypothesis `BirthTestsIn` replaced by `QFTyIPC.TestsLt … k`.  The only place the tests are
read is `gated_leaves_genLt` (via `QULfGate.gt_cases`, which returns `k' < k`).

Headline: **`QFTyIZone.zoneLt`** : `QFTyIPC.ZoneLtStmt Crec P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIZone

open ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1 QXFinal3 PX.FC

variable {L : ℕ}

/-! ## 1. Where a stored gate below one comes from, tests below the clock only -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- `QULfGate.gated_leaves_gen` with `hin` asked only for the births of clocks `k' < k`. -/
theorem gated_leaves_genLt (Q : Finset ℤ) (k : ℕ)
    (hin : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (boxS W.bp W.P o L (wPassC par W (wRunC par W D ω o Y0 F0 H k')).st.k q.2.2).sites ⊆ Q →
        (birthGate W ω o (wPassC par W (wRunC par W D ω o Y0 F0 H k')) q).1 = 1)
    (B : PP.Iv) (hB : ((wRunC par W D ω o Y0 F0 H k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt H k', q.2.1 = B ∧
      ¬ (boxS W.bp W.P o L (wPassC par W (wRunC par W D ω o Y0 F0 H k')).st.k q.2.2).sites ⊆ Q := by
  rcases QULfGate.gt_cases par W D ω o Y0 F0 H k B with h | ⟨k', hk', q, hq, hqB, he⟩
  · exact absurd h hB
  · refine ⟨k', hk', q, hq, hqB, fun hsub => hB ?_⟩
    rw [he]
    exact hin k' hk' q hq hsub

end Run

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- `QUZx.gated_leaves_dom` with the tests of the clocks `< k` only. -/
theorem gated_leaves_domLt {x : coords e → ℝ} {k : ℕ}
    (hx : QFTyIPC.TestsLt F par' γ L (ofBox e x) (maskL e r) (decH r.1) e k) (B : PP.Iv)
    (hB : ((runL F par' γ L e r x k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt (decH r.1) k', q.2.1 = B ∧
      ¬ (boxS F.bp (F.Pr γ (ofBox e x)) 0 L
        (wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x k')).st.k q.2.2).sites ⊆ resBox e :=
  gated_leaves_genLt par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0 _ I1Geom.reg0 (decH r.1)
    (resBox e) k (fun k' hk' q hq hsub => I1WAgree.birthGate_one par'.ϑ_one (hx k' hk' q hq hsub)) B hB

/-- `QUZx.miss_dom` with the tests of the clocks `< k` only: every core of gate `≠ 1` of the local run at `x`
at clock `k` misses `Kg k`. -/
theorem miss_domLt (hW : RowWit F par' γ L e r ω H μ j) {Kg : ℕ → Finset (Fin L)}
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg) {x : coords e → ℝ} {k : ℕ}
    (hx : QFTyIPC.TestsLt F par' γ L (ofBox e x) (maskL e r) (decH r.1) e k) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runL F par' γ L e r x k).F (runL F par' γ L e r x k).gt,
      c.2 ≠ 1 → Disjoint c.1 (Kg k) := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨k', hk', q, hq, hqB, hbox⟩ := gated_leaves_domLt hx Pc.iv hne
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

end Gate

/-! ## 2. E1 at a point with the tests below a clock -/

section Dom
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} {K Km Kg A : ℕ → Finset (Fin L)} {Dk Dq R : ℕ → ℕ} {N : ℕ}

/-- `QRM12ZL.clockOpen_tests` at a clock `k < N` with the tests of the clocks `< k` only. -/
theorem clockOpen_testsLt {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ} {k : ℕ}
    (hx : QFTyIPC.TestsLt F par' γ L (ofBox e x) (maskL e r) (decH r.1) e k)
    (hk : k < N) : QUZi.ClockOpen F par' γ L e r (F.D L) x Km Dk Dq k where
  gs := QUZx.gs_dom hL hW (by have := h.hN; omega) (h.agree k hk) (h.reach k hk) (F.D L) x
  gate := QUZ.gateOne_of_miss (miss_domLt hW h.kg1 h.kgm hx) (h.kmg k)
  diam := QUZx.allDiam_any hL (h.diam k hk) (F.D L) x
  recD := QUZx.recD_any hL (h.recD k hk) (F.D L) x

/-- `QRM12ZL.zc_run_tests` at a clock `k < N`, with the tests of the clocks `< k` only: `ZC (Km k)` after the
pass of clock `k`. Route: `QUZi.zc_run_loc` with horizon `k + 1 ≤ j + 1`; `ClockOpen` at every `k' ≤ k` from
`clockOpen_testsLt` with `TestsLt.mono`. -/
theorem zc_run_testsLt {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hL0 : 0 < L)
    (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ} {k : ℕ}
    (hx : QFTyIPC.TestsLt F par' γ L (ofBox e x) (maskL e r) (decH r.1) e k) (hk : k < N) :
    QUZ.ZC (Km k) ⟨QUGCdStmt.passD F par' γ L e r (F.D L) x k,
      (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).F,
      (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).gt⟩ :=
  (QUZi.zc_run_loc hL hW hamono hL0 (F.D L) x K Km Dk Dq R h.fam
    (N := k + 1) (by have := h.hN; omega)
    (fun k' hk' => clockOpen_testsLt hL hW h (hx.mono (by omega)) (by omega))).2 k (Nat.lt_succ_self k)

end Dom

/-! ## 3. The zone form of `opIn` at clock `k` -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- `QRM12ZL.zone_passD_tests` at clock `k` with the tests of the clocks `< k` only. -/
theorem zone_passD_testsLt (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    {k : ℕ} (hx : QFTyIPC.TestsLt (F3g Crec P q) par' γ L (ofBox e x) (maskL e r) (decH r.1) e k)
    (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmBg Crec P q cp r0 L e j k)
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st ∧
      QUSv.GuardSepZ ((F3g Crec P q).Pr γ (ofBox e x))
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (birthsAt (decH r.1) k)
        (QUFinP.KmBg Crec P q cp r0 L e j k) :=
  ⟨(zc_run_testsLt (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0
      (QUZi.rowIn_F3B_witg P q hγ hW hL0 hcp hcp' hr0) hx hk).s,
    QUZx.gs_dom (QXFinal.legal_X P.densityBound hγ) hW hk
      ((QUZi.ivmidZ_F3Bg P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)
      (QULr.reachAtom_Bg P q hγ (by omega) hW hk) ((F3g Crec P q).D L) x⟩

/-- `QRM12ZL.opInLoc_zone_tests` at clock `k` with the tests of the clocks `< k` only: the zone form of `opIn`. -/
theorem opInLoc_zone_testsLt (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    {k : ℕ} (hx : QFTyIPC.TestsLt (F3g Crec P q) par' γ L (ofBox e x) (maskL e r) (decH r.1) e k)
    (hk : k < j + 1) :
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmBg Crec P q cp r0 L e j k)ᶜ)
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ (QUFinP.KmBg Crec) P q cp r0 L e j k →
      ∀ (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) := by
  obtain ⟨hz, gs⟩ := zone_passD_testsLt P q hγ hW hL0 hcp hcp' hr0 hx hk
  exact ⟨fun τ i hi => QUZi.opIn_zone_out hz gs τ i hi, fun τ hS i hi => QUZi.opIn_zone_in hz gs τ hS i hi⟩

end F3g

/-! ## 4. The frozen statement -/

/-- **W-A headline**: `QFTyIPC.ZoneLtStmt` (the zone form of the completed `opIn` at clock `k` from the tests of
the clocks `< k`). -/
theorem zoneLt (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : QFTyIPC.ZoneLtStmt Crec P :=
  fun q par' γ hγ L e r ω H μ j hW hL0 x k hk hx =>
    opInLoc_zone_testsLt P q hγ hW hL0 (le_refl 833) (by omega) (by omega) hx hk

end QFTyIZone

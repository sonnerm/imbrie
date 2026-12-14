import imbrie.QRCol0Clock0
import imbrie.QUSwCoverT
import imbrie.QRD3Gen
import imbrie.QRD7Gen
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1JPass
import imbrie.QULtIv
import imbrie.QULtBox

/-! # QRColP · the collar operator clause at clocks ≥ 1: reductions and assembly

Round of 2026-12-09, item `QRColP`. Log: `QR_COLP_log.md`.

What this file proves (no hypothesis beyond `γ` in range unless named):

* `collarOpIn_of_pos`: `QRD7.CollarOpIn` from its part at clocks `t ≥ 1` (`CollarOpInPos`), clock `0` being
  `QRCol0.collarOpIn_clock0`. So D7's residual is reduced to clocks `≥ 1`.
* The witness-side reduction at clocks `≥ 1` (the `Dom` question of `QU_SW_log` §6), as a chain of named Props,
  each implying the next:
  `CollarCoverPos` (QUSw's `CoverT`, restricted to collar births and clocks `≥ 1`: one witness atom covers)
  `→ CollarReachPos` (the hull form: the local atom acts inside the hull of `B_τ` and the bookings of all the
  witness's assigned atoms; several witness atoms may cover, cells are ignored)
  `→ CollarOpInPos`.
  `collarReach_of_cover`, `collarOpInPos_of_reach`.
* `collarOpIn_F3_of_reach`, `gaugeStmt_routeART_F3_of_reach`: D7's corollaries from `CollarReachPos` only.
* `collarOpInPos_of_short`: non-vacuity of the open Prop's shape: at every row with `jOf ≤ 1` the clause
  at clocks `≥ 1` holds outright, so `QRD7.CollarOpIn` holds there with no hypothesis (`collarOpIn_row_short`).
* Class runs (D3): `ClsCollar0` (the clause at `k = 0`) and `ClsCollarPos` (at `k ≥ 1`), `clsCollar_of_split`,
  `clsStepF_F3_of_split`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRColP

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3

/-! ## D7: the local completed run -/

/-- **`QRD7.CollarOpIn` at clocks `t ≥ 1`** (verbatim shape, plus `1 ≤ t`). OPEN. -/
def CollarOpInPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **D7's residual is the clause at clocks `≥ 1`**: clock `0` is `QRCol0.collarOpIn_clock0`. -/
theorem collarOpIn_of_pos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarOpInPos P q par' γ) : QRD7.CollarOpIn P q par' γ := by
  intro L e n r hr h0 y hy t ht τ i hb ha hnt
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact QRCol0.collarOpIn_clock0 P q par' γ hγ L e n r hr h0 y hy τ i hb ha hnt
  · exact h L e n r hr h0 y hy t ht ht1 τ i hb ha hnt

/-- **The witness-side cover at collar births, clocks `≥ 1`** (QUSw's `CoverT` restricted to the births whose
box leaves `resBox e`, at every row witness): every local non-table atom assigned to `τ` acts inside the physical
booking of ONE non-table atom of the witness's state assigned to `B_τ`. OPEN (the `Dom` question). -/
def CollarCoverPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        ∃ i' : (FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)).st.aIdx,
          AsgAtom (FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)) (tB τ) i' ∧
          ¬ ((FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)).st.atom i').IsTable ∧
          MFI.SupportedOn
            ((FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)).st.part.phys
              ((FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)).st.atom i').book)
            ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **The reach form (weaker than the cover)**: every local non-table atom assigned to a collar birth `τ` of
clock `t ≥ 1` acts inside the hull of `B_τ` and of the bookings of ALL the witness's non-table atoms assigned to
`B_τ`. This is the cell-free form of the clause: the true guard is this hull snapped to the witness's cells
(`GF.guard_of_admC`), so only the far reach of the witness's assigned words matters. OPEN. -/
def CollarReachPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn
          (clip L (hullS (tB τ)
            (asgSites (FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t)) (tB τ))))
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- The hull of `B` and a set of sites lies in the clip of the guard (G5) of `B`, for any register. -/
theorem hull_sub_guard {L : ℕ} (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    clip L (hullS B (asgSites Z B)) ⊆ clip L (guardIv Z R B) := by
  refine clip_mono ?_
  have hB := I1UBirth.sub_snap R.cells B
  have hS := I1UBirth.sub_snap R.cells (hullS (PP.snap R.cells B) (asgSites Z B))
  have h1 : (hullS B (asgSites Z B)).Sub (hullS (PP.snap R.cells B) (asgSites Z B)) := by
    unfold hullS
    split_ifs
    · exact ⟨min_le_min_right _ hB.1, max_le_max_right _ hB.2⟩
    · exact hB
  exact ⟨hS.1.trans h1.1, h1.2.trans hS.2⟩

/-- The hull of `B_τ` and the witness's assigned bookings lies in the clip of the guard of `τ` (the local
history's births are the witness's, with the same `B`, `S`; (A2) as an identity, `GF.guard_of_admC`). -/
theorem hull_sub_tS {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ}
    (τ : TIx L (birthsAt (decH r.1) t)) :
    clip L (hullS (tB τ) (asgSites (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (tB τ))) ⊆
      clip L (I1VCompose.tS τ) := by
  obtain ⟨τ', hB, hS⟩ := QUSw.witTIx hW τ
  have hg := GF.guard_of_admC hW.2.1 t τ'
  rw [hB, hS] at hg
  rw [hg]
  exact hull_sub_guard _ _ _

/-- **The cover gives the reach form.** -/
theorem collarReach_of_cover (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (h : CollarCoverPos P q par' γ) : CollarReachPos P q par' γ := by
  intro L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt
  obtain ⟨i', ha', hnt', hs⟩ := h L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt
  refine hs.mono ((QUSw.phys_sub_asgSites ha' hnt').trans ?_)
  intro z hz
  have hne : (asgSites (FC.wPassC par' (WT (F3 P q) par' γ ω) (runT (F3 P q) par' γ L ω μ H t))
      (tB τ)).Nonempty := ⟨z, hz⟩
  unfold hullS
  rw [ite_eq_left hne]
  exact clip_mono ⟨min_le_right _ _, le_max_right _ _⟩ (I1UBirth.mem_clip_ivOf hz)

/-- **The reach form gives the clause at clocks `≥ 1`.** -/
theorem collarOpInPos_of_reach (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (h : CollarReachPos P q par' γ) : CollarOpInPos P q par' γ := by
  intro L e n r hr h0 y hy t ht ht1 τ i hb ha hnt
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  exact (h L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt).mono (hull_sub_tS hW τ)

/-- **`QRD7.CollarOpIn` from the reach form at clocks `≥ 1`.** -/
theorem collarOpIn_F3_of_reach (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarReachPos P q par' γ) : QRD7.CollarOpIn P q par' γ :=
  collarOpIn_of_pos P q par' hγ (collarOpInPos_of_reach P q par' γ h)

/-- **D7's gauge statement from the reach form at clocks `≥ 1`** (route ART; the route D7 uses, unchanged). -/
theorem gaugeStmt_routeART_F3_of_reach (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarReachPos P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  QRD7.gaugeStmt_routeART_F3 P q par' hγ (collarOpIn_F3_of_reach P q par' hγ h)

/-- **D7's gauge statement from the clause at clocks `≥ 1`.** -/
theorem gaugeStmt_routeART_F3_of_pos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarOpInPos P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  QRD7.gaugeStmt_routeART_F3 P q par' hγ (collarOpIn_of_pos P q par' hγ h)

/-! ## Non-vacuity: rows with one clock -/

/-- **At a row with `jOf ≤ 1` the clause at clocks `≥ 1` is empty**, so `QRD7.CollarOpIn` holds there with no
hypothesis (the content is `QRCol0.collarOpIn_clock0`). -/
theorem collarOpIn_row_short (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) (h0 : jOf (F3 P q).par e ≠ 0)
    (h1 : jOf (F3 P q).par e ≤ 1) (y : coords e → ℝ) (hy : y ∈ Dr'' (F3 P q) par' γ L e n r)
    (t : ℕ) (ht : t < jOf (F3 P q).par e)
    (τ : TIx L (birthsAt (decH r.1.1) t))
    (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx)
    (hb : ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e)
    (ha : AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i)
    (hnt : ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op := by
  have ht0 : t = 0 := by omega
  subst ht0
  exact QRCol0.collarOpIn_clock0 P q par' γ hγ L e n r hr h0 y hy τ i hb ha hnt

/-! ## D3: the class runs -/

section Cls
open PX.FH QPT2Cat QPT2Cover QPRLT2 I1JPass PX.LR
open QULt (Z2 KmT2)

/-- The first (completed, filtered) half of `QRD3.ClsCollar` at one class and clock. -/
abbrev ClsHalfC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  ∀ τ : TIx L (birthsAt c.hist k),
    ¬ clip L (I1VCompose.tS τ) ⊆
      KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k →
    ∀ a : (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c)
          c.hist (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.aIdx,
    AsgAtom (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c)
          c.hist (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)) (tB τ) a →
    ¬ ((wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c)
          c.hist (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.atom a).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c)
          c.hist (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)).st.atom a).op

/-- The second (formal) half of `QRD3.ClsCollar` at one class and clock. -/
abbrev ClsHalfF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  ∀ τ : TIx L (birthsAt c.hist k),
    ¬ clip L (I1VCompose.tS τ) ⊆
      KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k →
    ∀ a : (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.aIdx,
    AsgAtom (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (tB τ) a →
    ¬ ((gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.atom
        a).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st.atom
        a).op

/-- **`ClsCollar` at the class clock `k = 0`** (both states). OPEN: needs a clock-0 Cover for the class run. -/
def ClsCollar0 (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ClsHalfC T F γ r0 cp L ω j i c 0 ∧ ClsHalfF T F γ r0 cp L ω j i c 0

/-- **`ClsCollar` at the class clocks `1 ≤ k ≤ j`** (both states). OPEN: the class analogue of `CollarOpInPos`. -/
def ClsCollarPos (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → ClsHalfC T F γ r0 cp L ω j i c k ∧ ClsHalfF T F γ r0 cp L ω j i c k

/-- **`QRD3.ClsCollar` from its two parts.** -/
theorem clsCollar_of_split {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (h0 : ClsCollar0 T F γ r0 cp)
    (hp : ClsCollarPos T F γ r0 cp) : QRD3.ClsCollar T F γ r0 cp := by
  intro L ω j i t hj hf c hcd k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact h0 L ω j i t hj hf c hcd
  · exact hp L ω j i t hj hf c hcd k hk hk1

/-- **D3's `ClsStepF` at `F3`** from the class zone bundle and the two parts of the collar clause. -/
theorem clsStepF_F3_of_split (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hz : QRD3.ClsZone (T3 P q) (F3 P q) γ r0 cp)
    (h0 : ClsCollar0 (T3 P q) (F3 P q) γ r0 cp) (hp : ClsCollarPos (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  QRD3.clsStepF_F3 P q hγ hcp hcp' hr0 hz (clsCollar_of_split h0 hp)

end Cls

end QRColP

import imbrie.QUZiRun
import imbrie.QUSupStart
import imbrie.QUSurMeta
import imbrie.QUGCdReg2
import imbrie.QULpDiam
import imbrie.QULhL
import imbrie.QUSvAsg
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUZfDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUZiLoc · E1 on the local run of a row (block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 E1; log `imbrie/QU_ZI_log.md`.

The local run of a row witness at ANY sample `ofBox e x` and ANY rule `D` (`QUGCbStmt.runLD`): every input
of `QUZi.ClockR` that is a register, roster or metadata fact is discharged from existing lemmas
(`QUGCdReg.reg_runLD`, `cells_runLD`, `QUGCdReg2.gcell_runLD`, `pcoh_runLD`, `QUSur.runM_loc`,
`QUSur.g4_loc`, `QUGSep.glen_wit`, `QULp.cellLen_loc`); what remains per clock is
`GuardSepZ` (D4), `GateOne` (C6), the atom diameter (`AllDiam`) and the selected-record diameter.

* `glen_loc`: guards of the local history of clock `k` have at most `gk k` sites;
* `cellD_of_pcoh`, `cellD_loc`: cells of the local state at clock `t` span at most `gl (a t)` sites;
* `ClockOpen` (the four remaining per-clock inputs), **`clockR_loc`**, **`zc_run_loc`** (E1 on the local
  run, all clocks `≤ N ≤ j + 1`);
* D4 at witness samples: **`gs_loc`** (`GuardSepZ` at `Km k` of the local completed state after the pass,
  from the agreement of the two FORMAL runs after the pass on a box `A` and the reach of `Km k` in `A`:
  item 5 of E2). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1OpStep I1OpRun QUZ
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-- **Cells of a coherent partition span at most `C` sites** when every stored cell has at most `C + 1`
sites (free cells are single sites). -/
theorem cellD_of_pcoh {X : State L} {R : PP.Reg} (h : PCoh X R) {C : ℕ}
    (hl : ∀ d ∈ R.cells, d.len ≤ C + 1) :
    ∀ c, ∀ a ∈ X.part.cell c, ∀ b ∈ X.part.cell c, b.val ≤ a.val + C := by
  intro c a ha b hb
  cases hc : X.isPart c with
  | true =>
    obtain ⟨d, hd, he⟩ := h.stored c hc
    rw [he] at ha hb
    obtain ⟨ha1, ha2⟩ := mem_clip.1 ha
    obtain ⟨hb1, hb2⟩ := mem_clip.1 hb
    have hlen := hl d hd
    unfold PP.Iv.len at hlen
    omega
  | false =>
    obtain ⟨i, hi, -⟩ := h.free c hc
    rw [hi, Finset.mem_singleton] at ha hb
    subst ha hb
    exact Nat.le_add_right _ _

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The guards of the local history at clock `k` have at most `gk k` sites** ((A5) of the witness). -/
theorem glen_loc (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) (τ : TIx L (birthsAt (decH r.1) k)) :
    (I1VCompose.tS τ).len ≤ QUGSep.gk F.par k := by
  have hm : (birthsAt (decH r.1) k).get τ.1 ∈ birthsAt (decH r.1) k := List.get_mem _ _
  unfold birthsAt at hm
  obtain ⟨β, hβ, he⟩ := List.mem_map.1 hm
  obtain ⟨hβl, hβk⟩ := List.mem_filter.1 hβ
  have hk : β.k = k := of_decide_eq_true hβk
  have hS : I1VCompose.tS τ = β.S := by
    unfold I1VCompose.tS
    have he' : (birthsAt (decH r.1) k).get τ.1 = (β.C, β.B, β.S) := he.symm
    rw [he']
  rw [hS, ← hk]
  exact QUGSep.glen_wit hW ((QUGSep.mem_loc hW).1 hβl).1

/-- **The cells of the local state at clock `t ≤ j + 1` span at most `gl (a t)` sites** (stored cells are
guards of local births of clocks `< t`, `QULp.cellLen_loc`; free cells are single sites). -/
theorem cellD_loc (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j + 1) :
    ∀ c, ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c,
      ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c,
        b.val ≤ a.val + (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a t) := by
  refine cellD_of_pcoh (QUGCdReg2.pcoh_runLD hW D x t ht) fun d hd => ?_
  have hd' : d ∈ (PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty (decH r.1) t).cells := by
    have e1 : (QUGCbStmt.runLD F par' γ L e r D x t).F.cells = (I1Geom.fReg F.par (decH r.1) t).cells := by
      rw [QUGCdPair.runLD_F]
      rfl
    have e2 : (I1Geom.fReg F.par (decH r.1) t).cells =
        (PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty (decH r.1) t).cells := by
      rw [I1Geom.fReg_eq_toReg]
      rfl
    rw [← e2, ← e1]
    exact hd
  exact (QULp.cellLen_loc hW hamono t d hd').trans (Nat.le_succ _)

/-- **The four per-clock inputs of E1 on the local run that are NOT discharged here** (clock `k`, sample
`ofBox e x`, rule `D`): `GuardSepZ` at `Km k` after the pass (D4), gate one at `Km k` (C6), the atom
diameter `Dk k`, the selected-record diameter `Dr k`. -/
structure ClockOpen (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Diag L) (x : coords e → ℝ) (Km : ℕ → Finset (Fin L)) (Dk Dr : ℕ → ℕ) (k : ℕ) : Prop where
  gs : QUSv.GuardSepZ (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x k) (birthsAt (decH r.1) k)
    (Km k)
  gate : GateOne (Km k) (QUGCbStmt.runLD F par' γ L e r D x k)
  diam : QLPass.AllDiam (Dk k) (QUGCbStmt.runLD F par' γ L e r D x k).Y
  recD : ∀ i ∈ Weak.sel (F.Pr γ (ofBox e x)) (QUGCbStmt.runLD F par' γ L e r D x k).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.part.phys
      ((QUGCbStmt.runLD F par' γ L e r D x k).Y.st.ord.entry i).book,
    ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D x k).Y.st.part.phys
      ((QUGCbStmt.runLD F par' γ L e r D x k).Y.st.ord.entry i).book, b.val ≤ a.val + Dr k

/-- The cell bound of the local run at clock `t`: `0` at clock `0` (single-site start cells), `gk t`
after. -/
def cellB (F : RuleFam) (t : ℕ) : ℕ := if t = 0 then 0 else QUGSep.gk F.par t

theorem cellB_le (F : RuleFam) (t : ℕ) : cellB F t ≤ QUGSep.gk F.par t := by
  unfold cellB
  split_ifs <;> omega

/-- **`cellD_loc` with the bound `cellB`.** -/
theorem cellD_locB (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j + 1) :
    ∀ c, ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c,
      ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c, b.val ≤ a.val + cellB F t := by
  by_cases h0 : t = 0
  · subst h0
    refine cellD_of_pcoh (QUGCdReg2.pcoh_runLD hW D x 0 ht) fun d hd => ?_
    exact absurd hd (by simp [QUGCbStmt.runLD, FC.wRunPC, FC.wRunC, wStart, cc, I1Geom.reg0])
  · have e1 : cellB F t = (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a t) := by
      unfold cellB
      simp only [h0, ↓reduceIte]
      rfl
    rw [e1]
    exact cellD_loc hW hamono D x ht

/-- **`ClockR` on the local run** at every clock `k ≤ j` from the four open inputs `ClockOpen`. -/
theorem clockR_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (D : Diag L) (x : coords e → ℝ)
    {K Km : ℕ → Finset (Fin L)} {Dk Dr : ℕ → ℕ} {k : ℕ} (hk : k ≤ j)
    (ho : ClockOpen F par' γ L e r D x Km Dk Dr k) :
    ClockR par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) K Km Dk (cellB F) Dr (QUGSep.gk F.par) k where
  clock := QUGCdReg.reg_runLD hW D x (by omega)
  cells := QUGCdReg.cells_runLD hW D x hk
  gcell := QUGCdReg2.gcell_runLD hW D x (by omega)
  roster := (QUSur.runM_loc hL hW D x k (by omega)).roster.st
  g4 := fun τ _ q hq => QUSur.g4_loc hL hW D x hk τ q hq
  gs := ho.gs
  gate := ho.gate
  diam := ho.diam
  cellD := cellD_locB hW hamono D x (by omega)
  recD := ho.recD
  glen := glen_loc hW k

/-- **E1 on the local run of a row** (`QUZi.zc_run_loc`): any sample `ofBox e x`, any rule `D`, any zone
families with the clauses `FamZ` (cell bound `cellB F`, guard bound `gk`), `0 < L`, `N ≤ j + 1`: `ZC (K k)`
at every clock `k ≤ N` and `ZC (Km k)` after every pass `k < N`, given at each clock `k < N` only the four
open inputs `ClockOpen` (`GuardSepZ`, `GateOne`, the two diameters). -/
theorem zc_run_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hL0 : 0 < L) (D : Diag L) (x : coords e → ℝ)
    (K Km : ℕ → Finset (Fin L)) (Dk Dr R : ℕ → ℕ)
    (hf : FamZ K Km Dk (cellB F) Dr (QUGSep.gk F.par) R) {N : ℕ} (hN : N ≤ j + 1)
    (ho : ∀ k < N, ClockOpen F par' γ L e r D x Km Dk Dr k) :
    (∀ k ≤ N, ZC (K k) (QUGCbStmt.runLD F par' γ L e r D x k)) ∧
      (∀ k < N, ZC (Km k) ⟨QUGCdStmt.passD F par' γ L e r D x k,
        (QUGCbStmt.runLD F par' γ L e r D x k).F, (QUGCbStmt.runLD F par' γ L e r D x k).gt⟩) := by
  have h0 : PX.GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) :=
    QUSup.startS_fstartY_any _ (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)
  have hfb : I1VFrame.FBf (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st (cc I1Geom.reg0) := by
    intro c i _
    show Commute (((1 : unitaryGroup (Config L) ℂ)) : Op L) (I1FTens.Zs i)
    rw [OneMemClass.coe_one]
    exact Commute.one_left _
  exact zc_run_reg par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0 _ I1Geom.reg0 (decH r.1) rfl hL0 K Km
    Dk (cellB F) Dr (QUGSep.gk F.par) R N h0 (fun c => ⟨_, Partition.single_cell c⟩) rfl rfl hfb hf
    (fun k hk => clockR_loc hL hW hamono D x (by omega) (ho k hk))

/-- **D4 at witness samples** (`QUZi.gs_loc`): `GuardSepZ` at `Km k` of the local COMPLETED state after the
pass of clock `k ≤ j`, from the two-run input of E2 item 5 only: the agreement of the two FORMAL runs after
the pass on a box `A` (`LocEq A`, the shape of `QULh.LocIn.agree`) and the reach of `Km k` in `A` in the
local formal state (`QULh.Reach`, `LocIn.reach`). Route: `QULh.asgMR_of_agree` (the witness's metadata
assignment `asgM_formal_runT`), the roster identity of the local formal and completed states
(`sameRoster_loc`), `QUSv.GuardSepZ.of_asgMR` with `ClockH` (`QUGCdReg.reg_runLD`). No support clause. -/
theorem gs_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {V A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hagree : QLRun.LocEq A
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (hreach : QULh.Reach V A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))) :
    QUSv.GuardSepZ (F.Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) V := by
  have iF := QULh.interF_loc (par' := par') hL hW hk
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  have hkw : (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)).st.k =
      1 + k := QULh.fZ_clock (WT F par' γ ω) (F.D L) _ I1Geom.reg0 H k
  have hkl : (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)).st.k = 1 + k :=
    QULh.fZ_clock (WT F par' γ (QPLR.wL e ω)) (F.D L) _ I1Geom.reg0 (decH r.1) k
  have hb : (F.Pr γ (QPLR.wL e ω)).b (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω))
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)).st.k =
      (F.Pr γ ω).b (I1JPass.gpassF (F.Pr γ ω)
        (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)).st.k := by
    rw [hkw, hkl]
    rfl
  have hMF := QULh.asgMR_of_agree hagree hb iF.1 hreach (QULh.a0_loc hW k)
    (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)
  exact QUSv.GuardSepZ.of_asgMR (hMF.rIso e'.symm)
    (QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega))

end Loc

end QUZi

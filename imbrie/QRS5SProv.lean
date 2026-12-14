import imbrie.QRS5SStep
import imbrie.QUO2bHerm
import imbrie.QRS5ZAsm
import imbrie.QPRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QRS5PRow
import imbrie.QUZsStep
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5SProv · `ZCStepP` for the two providers of D8 (own run, `ringFrz`), with `StepZ` discharged

Round of 2026-12-09, item S5S, prefix `QRS5S`. Log: `imbrie/QR_S5S_log.md`.

* `zcStepP_of`: `QRS5Z.ZCStepP` of a provider run (table mode `false`) from `StepZ` and `RotIn` at the
  clock (`QRS5S.zc_stepT`).
* `g4_runR`: (G4) along ANY provider run (`QUSur.g4_of_runM` with GF's metadata invariant `RunMR`).
* `stepZ_row`: `StepZ` at `Kz (k+1)` of ANY provider run of a witnessed row at clock `k < jOf`, from the
  register facts (`RowReg`), the witness (collar), Hermiticity of the start, and `AsgMR` of the formal
  pass state (the `asg` field of `ProvIn`, provider independent).
* **`zcStepP_own`**, **`zcStepP_ringFrz`**: `ZCStepP` for the own provider `ownAt y` and for
  `ringFrz T (ownAt) false x y` (every tested birth in `T`), from `asg` and `rot` of `ProvIn` only. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QRS5S

open PX.FC I1OpStep I1OpRun I1WRun QUO2aRun QUGCfStep QRS5P QUZ

variable {L : ℕ}

/-! ## 1. Generic provider runs -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (R : Prov L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`ZCStepP` of a provider run with the run's tables** (mode `false`) from `StepZ` and `RotIn` at the
clock. -/
theorem zcStepP_of (hϑ : par.ϑ = W.ϑ) {K : Finset (Fin L)} {k : ℕ}
    (hs : StepZ W.P (cfg W.par (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k).Y.st.k) K
      (wPassC par W (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k))
      (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k).F (birthsAt H k))
    (hr : RotIn W.P D (wPassC par W (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k)) (birthsAt H k) K
      (fun c => R k c (wPassC par W (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k)))) :
    QRS5Z.ZCStepP par W R (fun _ _ => false) ω o Y0 F0 H K k := by
  intro h
  have hz := zc_stepT W D ω o (cfg W.par (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k).Y.st.k)
    (fun c => R k c (wPassC par W (wRunR par W R (fun _ _ => false) ω o Y0 F0 H k))) par hϑ h hs hr
  rw [wRunR_succ]
  exact hz

variable {par W R ω o Y0 F0 H}

/-- **(G4) along ANY provider run** (`QUSur.g4_of_runM` with `RunMR`): at a clock where GF's metadata
invariant holds, the stored cells are disjoint and the collar clause holds, the base of a pending record
assigned to a birth lies in its `B`. -/
theorem g4_runR {cn : TabMode} (hS : Sched W.P W.par) {j : ℕ}
    (hM : QRS5P.RunMR par W R cn ω o Y0 F0 H j)
    (hd : (wRunR par W R cn ω o Y0 F0 H j).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hcol : ∀ τ : TIx L (birthsAt H j),
      (PP.preimage (wRunR par W R cn ω o Y0 F0 H j).F.cells (tC τ) (W.par.cfg j).collar).Sub (tB τ)) :
    ∀ (τ : TIx L (birthsAt H j)) (q : (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st.pend.idx),
      AsgPend W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)) (tC τ) q →
        (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st.part.phys
            ((wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (tB τ) := by
  intro τ q hq
  obtain ⟨hgr, -, hIC⟩ := hq
  have hPC : PCoh (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st (wRunR par W R cn ω o Y0 F0 H j).F :=
    ⟨hM.pcoh.stored, hM.pcoh.free⟩
  refine GF.g4_of hPC hd hM.rosterZ (tC τ) (tB τ) _ (hcol τ) q hIC ?_
  have hreach := hM.rosterZ.p3.reach q
  have hs3 : W.P.s = 3 := hS.s
  have hZk : (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st.k = j + 1 := hM.k
  have hb : W.P.b (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st.k = W.par.a (j + 2) := by
    rw [hZk]; exact hS.a (j + 2)
  rw [hb] at hgr
  rw [hs3] at hreach
  have hcol3 : 3 * W.par.a (j + 2) ≤ (W.par.cfg j).collar := by
    show 3 * W.par.a (j + 2) ≤ ⌈W.par.K0 * (W.par.a (j + 1) : ℝ)⌉₊
    have hK0 := W.par.K0_ge
    have hr := W.par.hi_ratio (j + 1)
    have ha : (0 : ℝ) ≤ W.par.a (j + 1) := Nat.cast_nonneg _
    have hsc : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
    rw [hsc] at hK0
    have h1 : ((3 * W.par.a (j + 2) : ℕ) : ℝ) ≤ W.par.K0 * (W.par.a (j + 1) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hK0 ha]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

end Run

/-! ## 2. The row: `StepZ` of every provider run -/

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **`StepZ` at `Kz (k+1)` of ANY provider run of a witnessed row** (tables mode `false`), clock
`k < jOf`: register clauses from `RowReg`, (G4) from GF's metadata invariant and the witness's collar
clause, Hermiticity along the run, `BareF`, and `GuardSepZ` from the formal pass state's `AsgMR`. -/
theorem stepZ_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L) {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1))) :
    StepZ (WT F par' γ (ofBox e y)).P
      (cfg (WT F par' γ (ofBox e y)).par (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.k)
      (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k))
      (runR F par' γ L e r R (fun _ _ => false) y k).F (birthsAt (decH r.1) k) := by
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  have hM := provMR RR R (fun _ _ => false) k hk.le
  have hF : (runR F par' γ L e r R (fun _ _ => false) y k).F = I1Geom.fReg F.par (decH r.1) k := hM.F
  have hC : I1TStep.ClockH (runR F par' γ L e r R (fun _ _ => false) y k).F (birthsAt (decH r.1) k) := by
    rw [hF]; exact RR.hck k hk
  have hcells : (commitBs (cfg (WT F par' γ (ofBox e y)).par
      (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.k)
      (runR F par' γ L e r R (fun _ _ => false) y k).F (birthsAt (decH r.1) k)).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    have hF1 : (runR F par' γ L e r R (fun _ _ => false) y (k + 1)).F =
        I1Geom.fReg F.par (decH r.1) (k + 1) := (provMR RR R (fun _ _ => false) (k + 1) hk).F
    have e1 : (commitBs (cfg (WT F par' γ (ofBox e y)).par
        (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.k)
        (runR F par' γ L e r R (fun _ _ => false) y k).F (birthsAt (decH r.1) k)).cells =
        (runR F par' γ L e r R (fun _ _ => false) y (k + 1)).F.cells := rfl
    rw [e1, hF1]
    exact RR.hfd _ hk
  have h0 := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hb0 : BareF (startL F par' γ L e r y).st := fun j src hk' => ⟨h0.s.diag j, h0.s.bare j src hk'⟩
  have hH := (QUO2b.hermSt_wRunR (par := par') (W := WT F par' γ (ofBox e y)) (R := R)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) h0.herm k).2
  have hbk := (QRS5Z.bareF_runR par' (WT F par' γ (ofBox e y)) R (fun _ _ => false) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) hb0 k).2
  have hg4 := g4_runR (PX.SJ.withRq_sched F.bp (F.P γ) (ofBox e y) 0 hL.sched) hM
    (by erw [hF]; exact RR.hfd k hk.le)
    (fun τ => by erw [hF]; exact QUSur.collar_loc hW (by omega) τ)
  exact QUZi.stepZ_of hC hcells (QRS5Z.gs_prov RR R (fun _ _ => false) hk hA) hH hbk
    (fun τ _ q hq => hg4 τ q hq)

/-! ## 3. The two providers -/

/-- A birth of clock `k < jOf` whose guard lies in the zone box `Kz (k+1)` is tested (ring guards miss
every zone box, `ringFar_zone`; every birth is tested or ring). -/
theorem tested_of_zone {r : RowKey} {y : coords e → ℝ} {k : ℕ} (hk : k < jOf F.par e)
    (τ : TIx L (birthsAt (decH r.1) k)) (hBS : (tB τ).Sub (I1VCompose.tS τ))
    (hV : clip L (I1VCompose.tS τ) ⊆ Kz F par' γ L e r y (k + 1)) :
    Tested F γ L e r y k ((birthsAt (decH r.1) k).get τ.1) := by
  rcases tested_or_ring F γ L e r y (List.get_mem _ _) hk with ht | hR
  · exact ht
  · exfalso
    have hd := ringFar_zone (F := F) (par' := par') (γ := γ) (L := L) (e := e) r y k _ hR
    obtain ⟨z, hz⟩ := τ.2
    have hzS : z ∈ clip L (I1VCompose.tS τ) := clip_mono hBS hz
    exact Finset.disjoint_left.1 hd hzS (hV hzS)

/-- **`ZCStepP` for the own provider `ownAt y`** (the local run), from `StepZ` and `RotSupp`. -/
theorem zcStepP_own {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1)))
    (hrot : RotSupp (fun c => ownAt F γ L e y k c (wPassC par' (WT F par' γ (ofBox e y))
      (runR F par' γ L e r (ownAt F γ L e y) (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1))) :
    QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y)) (ownAt F γ L e y) (fun _ _ => false) (ofBox e y) 0
      (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k :=
  zcStepP_of par' (WT F par' γ (ofBox e y)) (F.D L) (ownAt F γ L e y) (ofBox e y) 0 _ I1Geom.reg0
    (decH r.1) rfl (stepZ_row hL hW RR _ hk hA)
    ⟨hrot, fun _ _ => rfl, fun _ => ⟨_, rfl⟩⟩

/-- **`ZCStepP` for the intermediate provider `ringFrz T ownAt false x y`** (tested births in `T`
in-run, the others frozen at the frames of the run at `x`), from `StepZ` and `RotSupp`. At an in-zone
birth the provider IS the rule's rotation at its own state (the birth is tested, `tested_of_zone`);
every rotation, frozen or not, is a value of `sRot`, hence controlled on its `B`. -/
theorem zcStepP_ringFrz {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (T : Bix → Prop)
    (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1)))
    (hrot : RotSupp (fun c => QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y k c
      (wPassC par' (WT F par' γ (ofBox e y))
        (runR F par' γ L e r (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
          (fun _ _ => false) y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1))) :
    QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y))
      (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y) (fun _ _ => false)
      (ofBox e y) 0 (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k := by
  have hs := stepZ_row hL hW RR (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
    hk hA
  refine zcStepP_of par' (WT F par' γ (ofBox e y)) (F.D L) _ (ofBox e y) 0 _ I1Geom.reg0 (decH r.1) rfl
    hs ⟨hrot, fun τ hV => ?_, fun τ => ?_⟩
  · have hT := hTT k _ (tested_of_zone hk τ (hs.clock.BS _ (List.get_mem _ _)) hV)
    simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte]
    rfl
  · by_cases hT : T (k, (birthsAt (decH r.1) k).get τ.1)
    · simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte]
      exact ⟨_, rfl⟩
    · simp only [QPD8b.ringFrz, mixProv, hT, ↓reduceIte]
      exact ⟨_, rfl⟩

end Row

end QRS5S

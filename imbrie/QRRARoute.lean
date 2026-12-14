import imbrie.QRD7Row
import imbrie.QPFRowGenEnd
import imbrie.QPS3Herm
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QRRARoute · repair (a) of S2: the route with canonical tables at the frozen births

Log: `imbrie/QR_RA_log.md`. Michael's decision of 2026-12-09: canonical tables at frozen births.

* **`routeAC ρ`** = `⟨ρ.tst, modeOf ρ.tst, pvAG ρ⟩`: the tested births frozen with the aligned provider (as on
  `routeARTG`), their tables written canonically, every other table as the run writes it. It IS the existing
  generic route B with the aligned provider (`routeAC_eq_routeBG`) and, at `rowI`, QUO2b's `routeA`
  (`routeAC_rowI`). Its frozen births are those of `routeARTG` (`ixG_routeAC`).
* `herm_canonTab`, `herm_outStR`, **`hermSt_wRunR_any`**: Hermiticity along the provider copy for EVERY table
  mode (QUO2b's `hermSt_wRunR` has the run's tables only).
* `outR_mode_congr`, **`wRunR_mode_congr`**: two copies whose modes differ only at births whose run table IS the
  canonical table of its assigned sum are the same run.
* **`ftab_canon`**: (TC) from (BL), (BS), a Hermitian state and the rule `D_full` (the run's own table `T K T*` is
  `canonTab (clip B) K`; `I1VFrame.Ftab_isDiag` + `QUO2aRun.conj_canonTab`).
* **`tabCanonG_of_loc`**: (TC) at every clock and every mode from QUGCd's `LocRunHypG` (generic row);
  **`tabCanon_of_locRun`**: the same at a family row (`QUP3.TabCanon`, the input of
  `QPD7.gaugeStmt_routeA_F3_opIn`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QRRA

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC PX.GF PX.GF.SP2 QUO2aRun QPFRow
  QPFRowGen QPRun QPT1Def QPT1Price QPRLT1 QPRLK

/-! ## 1. The route -/

section Route
variable (ρ : FormalRow)

/-- **The repaired route**: frozen births = tested births, aligned provider, canonical tables exactly at the
frozen births. -/
def routeAC : RouteG ρ := ⟨ρ.tst, modeOf ρ.tst, pvAG ρ⟩

/-- It is the existing generic route B with the aligned provider. -/
theorem routeAC_eq_routeBG : routeAC ρ = routeBG ρ (pvAG ρ) := rfl

/-- **The repair property**: every frozen birth writes its table canonically. -/
theorem routeAC_canon {b : Bix} (h : (routeAC ρ).T b) : (routeAC ρ).cn b.1 b.2 = true :=
  decide_eq_true h

/-- The other births keep the run's tables. -/
theorem routeAC_run {b : Bix} (h : ¬ (routeAC ρ).T b) : (routeAC ρ).cn b.1 b.2 = false :=
  decide_eq_false h

/-- The frozen births are those of `routeARTG` (only the table modes differ). -/
theorem ixG_routeAC : IxG (routeAC ρ) = IxG (routeARTG ρ) := rfl

theorem routeAC_T : (routeAC ρ).T = (routeARTG ρ).T := rfl
theorem routeAC_pv : (routeAC ρ).pv = (routeARTG ρ).pv := rfl

end Route

/-- **At `rowI`, `routeAC` is QUO2b's `routeA`** (= QUO2a's route B with the aligned provider). -/
theorem routeAC_rowI {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') :
    routeI F par' γ (QUO2b.routeA F par' γ) L e n r = routeAC (rowI F par' γ L e n r) := by
  show (⟨_, _, QUO2b.pvA F par' γ L e n r⟩ : RouteG (rowI F par' γ L e n r)) = ⟨_, _, _⟩
  rw [pvA_eq]
  rfl

/-! ## 2. Hermiticity for every table mode -/

section Herm
variable {L : ℕ}

/-- A canonical table is Hermitian (a direct sum of real diagonals). -/
theorem herm_canonTab (Q : Finset (Fin L)) (A : Op L) : star (canonTab Q A) = canonTab Q A := by
  unfold canonTab
  rw [BHFibers.star_join]
  congr 1
  funext e
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext a
  simp

/-- The output of a step is Hermitian for every table mode when its input is (any rotations). -/
theorem herm_outStR {Z : GState L} (g : PX.PW.GData Z) (cn : g.tIdx → Bool) (hZ : I1WHerm.HermSt Z.st) :
    I1WHerm.HermSt (outStR g cn) := by
  have h := I1WHerm.herm_out g hZ
  refine ⟨h.ord, h.pend, fun j => ?_⟩
  rcases j with j | τ
  · exact h.atom (.inl j)
  · show star (outAtom g cn (.inr τ)).op = (outAtom g cn (.inr τ)).op
    by_cases hc : cn τ = true
    · rw [QUP3.outAtom_inr_true g cn τ hc]
      exact herm_canonTab _ _
    · have hc' : cn τ = false := by simpa using hc
      have e1 : outAtom g cn (.inr τ) = outAtom g (fun _ => false) (.inr τ) := by
        rw [QUP3.outAtom_inr_false g cn τ hc', QUP3.outAtom_inr_false g _ τ rfl]
      rw [e1, outAtom_false]
      exact h.atom (.inr τ)

/-- **Hermiticity along the provider copy, every provider and every table mode**, from a Hermitian start. -/
theorem hermSt_wRunR_any {par : I1FRun.Params} {W : WPar} {R : Prov L} {cn : TabMode} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (h0 : I1WHerm.HermSt Y0.st) :
    ∀ j, I1WHerm.HermSt (wRunR par W R cn ω o Y0 F0 H j).Y.st ∧
      I1WHerm.HermSt (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st := by
  intro j
  induction j with
  | zero =>
    have h : I1WHerm.HermSt (wRunR par W R cn ω o Y0 F0 H 0).Y.st := h0
    exact ⟨h, herm_cpassC W.P _ _ _ h (fun i => splitT_herm_ord par _ h i)⟩
  | succ j ih =>
    have h1 : I1WHerm.HermSt (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y.st :=
      herm_outStR _ _ ih.2
    exact ⟨h1, herm_cpassC W.P _ _ _ h1 (fun i => splitT_herm_ord par _ h1 i)⟩

end Herm

/-! ## 3. Table modes that agree up to canonical tables give the same run -/

section Mode
variable {L : ℕ}

/-- **Two modes give the same output** when, at every table where they differ, the run's table is the
canonical table of its assigned sum. -/
theorem outR_mode_congr {Z : GState L} (g : PX.PW.GData Z) (cn cn' : g.tIdx → Bool)
    (h : ∀ τ, cn τ ≠ cn' τ → g.Ftab τ = canonTab (g.tCore τ) (g.Atab τ)) : outR g cn = outR g cn' := by
  have ha : outAtom g cn = outAtom g cn' := by
    funext a
    rcases a with j | τ
    · rfl
    · by_cases hd : cn τ = cn' τ
      · show cond (cn τ) _ _ = cond (cn' τ) _ _
        rw [hd]
      · have hF := h τ hd
        rcases hc : cn τ with _ | _ <;> rcases hc' : cn' τ with _ | _
        · exact absurd (hc.trans hc'.symm) hd
        · rw [QUP3.outAtom_inr_false g cn τ hc, QUP3.outAtom_inr_true g cn' τ hc', hF]
        · rw [QUP3.outAtom_inr_true g cn τ hc, QUP3.outAtom_inr_false g cn' τ hc', hF]
        · exact absurd (hc.trans hc'.symm) hd
  unfold outR outStR
  rw [ha]

variable (par : I1FRun.Params) (W : WPar)

/-- **Mode congruence of the copy**: if the providers agree on the states of the second run and, at every
birth where the modes differ, the second run's table is canonical, the two copies are the same run. -/
theorem wRunR_mode_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (hR : ∀ j < N, ∀ q ∈ birthsAt H j,
      R1 j q (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)) =
        R2 j q (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)))
    (hc : ∀ j < N, ∀ τ : TIx L (birthsAt H j),
      cn1 j ((birthsAt H j).get τ.1) ≠ cn2 j ((birthsAt H j).get τ.1) →
        (stepDataT W.P (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j))
          (QUP3.regAt W (birthsAt H j) (wRunR par W R2 cn2 ω o Y0 F0 H j)) (birthsAt H j)
          (fun i => R2 j ((birthsAt H j).get i)
            (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)))).Ftab τ =
        canonTab (clip L (tB τ))
          ((stepDataT W.P (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j))
            (QUP3.regAt W (birthsAt H j) (wRunR par W R2 cn2 ω o Y0 F0 H j)) (birthsAt H j)
            (fun i => R2 j ((birthsAt H j).get i)
              (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)))).Atab τ)) :
    wRunR par W R1 cn1 ω o Y0 F0 H N = wRunR par W R2 cn2 ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [wRunR_succ, wRunR_succ,
      ih (fun j hj => hR j (Nat.lt_succ_of_lt hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj))]
    set x := wRunR par W R2 cn2 ω o Y0 F0 H N
    have ht : (fun i => R1 N ((birthsAt H N).get i) (FC.wPassC par W x)) =
        (fun i => R2 N ((birthsAt H N).get i) (FC.wPassC par W x)) :=
      funext fun i => hR N (Nat.lt_succ_self N) _ (List.get_mem _ i)
    have ho := outR_mode_congr (stepDataT W.P (FC.wPassC par W x) (QUP3.regAt W (birthsAt H N) x)
      (birthsAt H N) (fun i => R2 N ((birthsAt H N).get i) (FC.wPassC par W x)))
      (fun τ => cn1 N ((birthsAt H N).get τ.1)) (fun τ => cn2 N ((birthsAt H N).get τ.1))
      (fun τ hτ => hc N (Nat.lt_succ_self N) τ hτ)
    unfold wStepR opStepT
    rw [ht]
    exact congrArg (fun s : GState L => (⟨s, _, _⟩ : WSt L)) ho

end Mode

/-! ## 4. (TC) from (BL), (BS) and a Hermitian state -/

section TC
variable {L : ℕ} (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- **(TC)**: under (BL), (BS) and a Hermitian state, with the rule `D_full`, every new table written as the
run writes it (`T K_B T*`) IS the canonical table of its assigned sum. -/
theorem ftab_canon (D : Diag L) (hD : D = QPDFull.Dfull L) (hH : I1WHerm.HermSt Z.st)
    (hl : I1VFrame.BirthLoc P Z R' bs) (hs : I1VFrame.BirthSep P Z R' bs) (τ : TIx L bs) :
    (stepData P D Z R' bs).Ftab τ = canonTab (clip L (tB τ)) ((stepData P D Z R' bs).Atab τ) := by
  subst hD
  have hK := I1VFrame.Atab_eq P (QPDFull.Dfull L) Z R' bs hs τ
  have hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ))
      ((stepData P (QPDFull.Dfull L) Z R' bs).Atab τ) := by
    rw [hK]
    exact (hl τ).2
  have key := rsG_conj_gates ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((stepData P (QPDFull.Dfull L) Z R' bs).T (sCell R' bs τ))
    ((stepData P (QPDFull.Dfull L) Z R' bs).Atab τ) hX
    (I1VFrame.T_supp P (QPDFull.Dfull L) Z R' bs hl _)
    ((sPart L R').parts (stepData P (QPDFull.Dfull L) Z R' bs).T)
    (Partition.parts_supported _ _ (I1VFrame.T_supp P (QPDFull.Dfull L) Z R' bs hl))
    (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ((sPart L R').cell_disjoint hc))
  have e1 : (stepData P (QPDFull.Dfull L) Z R' bs).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (stepData P (QPDFull.Dfull L) Z R' bs).T) : Op L) *
        (stepData P (QPDFull.Dfull L) Z R' bs).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (stepData P (QPDFull.Dfull L) Z R' bs).T) : Op L) :=
    rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩,
    I1VFrame.T_of_cell P (QPDFull.Dfull L) Z R' bs hs τ, hK, QPDFull.sRot_Dfull]
  exact conj_canonTab _ _ (hs.flips τ) (fun e => (I1VFrame.birthOp_herm P Z hH _ _).submatrix _)

end TC

/-! ## 5. (TC) from `LocRunHypG` (generic row) and from `LocRunHyp` (family row) -/

section TCG
variable (ρ : FormalRow)

/-- **(BS) at every clock before the row's**, from `LocRunHypG` (companion of `QRD7.own_supp_loc_gen`). -/
theorem own_sep_loc_gen (y : ρ.κ → ℝ) (h : QRD7.LocRunHypG ρ y) {j : ℕ} (hj : j < ρ.clock) :
    I1VFrame.BirthSep (W ρ y).P (QRD7.ZAG ρ y j) (QRD7.RgG ρ y j) (QRD7.bsG ρ j) := by
  have hrun := QUGCdRun.h1_wRunC (par := ρ.par') (W := W ρ y) (D := ρ.F.D ρ.L) (ω := ρ.emb y) (o := 0)
    (F0 := I1Geom.reg0) (H := ρ.hist) h.1 rfl ρ.clock h.2
  have hBS := ((hrun j hj.le).2 hj).2
  have hrunEq : QRD7.runAG ρ y j = FC.wRunC ρ.par' (W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (start ρ y)
      I1Geom.reg0 ρ.hist j := runG_own ρ y j
  unfold QRD7.ZAG QRD7.RgG QRD7.bsG
  rw [hrunEq]
  exact hBS

/-- **(TC) at a generic row from `LocRunHypG`**, every table mode, every clock before the row's (rule `D_full`;
the Hermitian start is unconditional, `QPS3.herm_start`). -/
theorem tabCanonG_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (cn : TabMode) (y : ρ.κ → ℝ)
    (h : QRD7.LocRunHypG ρ y) {j : ℕ} (hj : j < ρ.clock) : QRD7.TabCanonG ρ cn y j := by
  intro τ _
  have hl := (QRD7.own_supp_loc_gen ρ y h hj).2.2.1
  have hs := own_sep_loc_gen ρ y h hj
  have hH : I1WHerm.HermSt (QRD7.ZAG ρ y j).st :=
    (QUO2b.hermSt_wRunR (par := ρ.par') (W := W ρ y) (R := ownG ρ y) (ω := ρ.emb y) (o := 0)
      (F0 := I1Geom.reg0) (H := ρ.hist) (QPS3.herm_start ρ y) j).2
  exact ftab_canon (W ρ y).P (QRD7.ZAG ρ y j) (QRD7.RgG ρ y j) (QRD7.bsG ρ j) (ρ.F.D ρ.L) hD hH hl hs τ

end TCG

section TCF
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)

/-- (BS) of the local run at a family row, from `LocRunHyp` (companion of `QPD7.own_supp_loc`). -/
theorem own_sep_loc (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y) {j : ℕ} (hj : j < jOf F.par e) :
    I1VFrame.BirthSep (F.Pr γ (ofBox e y)) (QUP3.ZAy F par' γ L e r y j) (QPD7.Rj F par' γ L e r y j)
      (QUP3.bsj r j) := by
  have hrun := QUGCdRun.h1_wRunC (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1.1) h.start rfl (jOf F.par e) h.clock
  have hBS := ((hrun j hj.le).2 hj).2
  have hrunEq : QUP3.runAy F par' γ L e r y j =
      wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0
        (fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1) j := by
    rw [QPD7.runAy_eq]
    rfl
  show I1VFrame.BirthSep (F.Pr γ (ofBox e y)) (wPassC par' (QUP3.Wy F par' γ e y) (QUP3.runAy F par' γ L e r y j))
    (QUP3.regAt (QUP3.Wy F par' γ e y) (QUP3.bsj r j) (QUP3.runAy F par' γ L e r y j)) (QUP3.bsj r j)
  rw [hrunEq]
  exact hBS

/-- **(TC) at a family row (`QUP3.TabCanon`, the input of `QPD7.gaugeStmt_routeA_F3_opIn`)** from `LocRunHyp`,
every table mode, a Hermitian local start, the rule `D_full`. -/
theorem tabCanon_of_locRun (hD : F.D L = QPDFull.Dfull L) (cn : TabMode)
    (h0 : I1WHerm.HermSt (QUP3.Y0y F par' γ L e r y).st)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y) {j : ℕ} (hj : j < jOf F.par e) :
    QUP3.TabCanon F par' γ L e r y cn j := by
  intro τ _
  have hl := (QPD7.own_supp_loc F par' γ L e r y h hj).2.2.1
  have hs := own_sep_loc F par' γ L e r y h hj
  have hH : I1WHerm.HermSt (QUP3.ZAy F par' γ L e r y j).st :=
    (QUO2b.hermSt_wRunR (par := par') (W := QUP3.Wy F par' γ e y) (R := ownAt F γ L e y) (ω := ofBox e y)
      (o := 0) (F0 := I1Geom.reg0) (H := decH r.1.1) h0 j).2
  exact ftab_canon (F.Pr γ (ofBox e y)) (QUP3.ZAy F par' γ L e r y j) (QPD7.Rj F par' γ L e r y j)
    (QUP3.bsj r j) (F.D L) hD hH hl hs τ

end TCF

end QRRA

import imbrie.QUZkB
import imbrie.QPS3Herm
import imbrie.QPFRowI
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPFRowGenEnd
import imbrie.QXFinal3

/-! # QRS3Ctx · S3 (endpoint bound P6) at `F3`: `CtxG` at every Type I row, no hypothesis

Log `imbrie/QR_S3_log.md`.

* `rowIn_mono`: `RowIn` is antitone in the clock count `N`;
* `zoneRun_rowI_F3`: QPS3's `ZoneRunG` at the Type I row of `F3` (zone and value box `KmB … (jOf e)`), at every
  point of `Dr''`, from `QUZi.rowIn_F3B_wit` (RowIn fully discharged at `gdB`) and `QUFinP.hSm_B` (the
  geometric input `hSm` at `gdB`);
* `ctxG_F3`: `CtxG` there. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRS3

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP
open QPRun QPT1Price QPRLT1 QPRLK QPFRow QPFRowGen QXFinal3

/-- **`RowIn` for fewer clocks.** -/
theorem rowIn_mono {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} {K Km Kg A : ℕ → Finset (Fin L)}
    {Dk Dq R : ℕ → ℕ} {N N' : ℕ} (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N)
    (hN : N' ≤ N) : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N' where
  fam := h.fam
  hN := hN.trans h.hN
  kmg := h.kmg
  kg1 := h.kg1
  kgm := h.kgm
  agree := fun k hk => h.agree k (lt_of_lt_of_le hk hN)
  reach := fun k hk => h.reach k (lt_of_lt_of_le hk hN)
  diam := fun k hk => h.diam k (lt_of_lt_of_le hk hN)
  recD := fun k hk => h.recD k (lt_of_lt_of_le hk hN)

theorem sched_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (m : ℕ) :
    ((F3 P q).P γ).a m = (F3 P q).par.a m := rfl

/-- **QPS3's `ZoneRunG` at every Type I row of `F3` with a witnessed base** (zone and value box `KmB` at the
row's clock `jOf e`), at every point of `Dr''`, clocks `< jOf e`. `833 ≤ c_p ≤ 4000`, `r0 ≤ 481` is the
coupling range of the gdB induction. -/
theorem zoneRun_rowI_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} (hL0 : 0 < L) {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) :
    QPS3.ZoneRunG (rowI (F3 P q) par' γ L e n r)
      (fun _ k => QUFinP.KmB P q cp r0 L e (jOf (F3 P q).par e) k)
      (fun _ k => QUFinP.KmB P q cp r0 L e (jOf (F3 P q).par e) k) := by
  obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hr
  have hW : RowWit (F3 P q) par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hBt, hj, hk, hm⟩
  have hJ : jOf (F3 P q).par e = j := jOf_eq (by rw [← sched_F3 P q γ]; exact hj)
  have hin := QUZi.rowIn_F3B_wit P q hγ hW hL0 hcp hcp' hr0
  have hin' := rowIn_mono hin (N' := jOf (F3 P q).par e) (by omega)
  have := QUZx.zoneRun_rowI (n := n) (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0 hin'
    (QUFinP.hSm_B P q γ hcp' hr0 L e j (QPLR.wL e ω))
  rw [hJ]
  exact this

/-- **`CtxG` at every Type I row of `F3`, no hypothesis beyond the row's witnessed base and the coupling range**
(`833 ≤ c_p ≤ 4000`, `r0 ≤ 481`, `γ` in range). Also `L = 0` (trivial: there are no sites). -/
theorem ctxG_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) :
    CtxG (rowI (F3 P q) par' γ L e n r) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro x hx b hb e'
    refine ⟨fun i => Fin.elim0 i.1, ?_⟩
    have : e' = I1WRun.ctxOut _ _ (fun i : ↥(clip 0 b.2.2.2 \ clip 0 b.2.2.1) => Fin.elim0 i.1) :=
      funext fun i => Fin.elim0 i.1
    rw [← this]
  · exact QPS3.ctxG_of_zoneRun _ (zoneRun_rowI_F3 P q hγ hcp hcp' hr0 hL0 hr)

/-- **S3 at `F3`, Type I: `endGR_P6` at gap factor `2` whose only remaining hypothesis is `RelModG`**
(besides the generic pair set `Pr ⊆ dom × dom`, the gap test `TestGapG` is `QPFRowI.testGap_rowI`,
`HermStartG` is `QPS3.hermStartG`, the canonical rule is `QPDFull.Dfull_canon`, `CtxG` is `ctxG_F3`). -/
theorem endGR_P6_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop} {S : Finset (coords e)}
    (θ : QUO2aRun.Bix → (coords e) → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ Dr'' (F3 P q) par' γ L e n r ∧ y ∈ Dr'' (F3 P q) par' γ L e n r)
    (hrel : RelModG (rowI (F3 P q) par' γ L e n r) Pr S θ) :
    QPFRowRad.EndGR (routeARTG (rowI (F3 P q) par' γ L e n r)) Pr S (fun b _ c' =>
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6 (rowI (F3 P q) par' γ L e n r) (by norm_num : (0 : ℝ) < 2)
    (QPDFull.Dfull_canon L) (QPFRow.testGap_rowI _ _ _ _ _ _ _) θ hPd
    (QPS3.hermStartG _) (ctxG_F3 P q hγ hcp hcp' hr0 hr) hrel

/-- **S3 at `F3`, Type II (fallback): `endGR_P6` at the class row with the zone hypothesis `ZoneCtxG` named.**
`ZoneCtxG (rowII …)` is exactly "per tested birth and point of `D_c`: `ZInv Z` of the post-pass class state of its
clock, `clip S ⊆ Z`, and the booking clause `AsgIn (clip S)`". It is NOT discharged here (no class-run zone
bundle exists in the tree; see `QR_S3_log.md`). `HermStartG` and the canonical rule are unconditional; the gap
test `TestGapG` (Type II: A8) is the generic input of `endGR_P6`. -/
theorem endGR_P6_F3_II (P : DisorderLaw) (q : Par) (T : QPT2Cat.T2Par) {γ : ℝ} {L : ℕ} {e : CD.Key}
    {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {cG : ℝ} (hc : 0 < cG)
    (hgap : TestGapG (QPFRow.rowII T (F3 P q) γ L e c h) cG)
    {Pr : ((QPFRow.rowII T (F3 P q) γ L e c h).κ → ℝ) → ((QPFRow.rowII T (F3 P q) γ L e c h).κ → ℝ) → Prop}
    {S : Finset (QPFRow.rowII T (F3 P q) γ L e c h).κ}
    (θ : QUO2aRun.Bix → (QPFRow.rowII T (F3 P q) γ L e c h).κ → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ (QPFRow.rowII T (F3 P q) γ L e c h).dom ∧
      y ∈ (QPFRow.rowII T (F3 P q) γ L e c h).dom)
    (hzone : QPS3.ZoneCtxG (QPFRow.rowII T (F3 P q) γ L e c h))
    (hrel : RelModG (QPFRow.rowII T (F3 P q) γ L e c h) Pr S θ) :
    QPFRowRad.EndGR (routeARTG (QPFRow.rowII T (F3 P q) γ L e c h)) Pr S (fun b _ c' =>
      4 / cG * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6 (QPFRow.rowII T (F3 P q) γ L e c h) hc (QPDFull.Dfull_canon L) hgap θ hPd
    (QPS3.hermStartG _) (QPS3.ctxG_of_zoneCtx _ hzone) hrel

end QRS3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QRS3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP
open QPRun QPT1Price QPRLT1 QPRLK QPFRow QPFRowGen QXFinal3

theorem sched_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (m : ℕ) :
    ((F3g Crec P q).P γ).a m = (F3g Crec P q).par.a m := rfl

theorem zoneRun_rowI_F3g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} (hL0 : 0 < L) {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) :
    QPS3.ZoneRunG (rowI (F3g Crec P q) par' γ L e n r)
      (fun _ k => (QUFinP.KmBg Crec) P q cp r0 L e (jOf (F3g Crec P q).par e) k)
      (fun _ k => (QUFinP.KmBg Crec) P q cp r0 L e (jOf (F3g Crec P q).par e) k) := by
  obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hr
  have hW : RowWit (F3g Crec P q) par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hBt, hj, hk, hm⟩
  have hJ : jOf (F3g Crec P q).par e = j := jOf_eq (by rw [← (sched_F3g (Crec := Crec)) P q γ]; exact hj)
  have hin := QUZi.rowIn_F3B_witg P q hγ hW hL0 hcp hcp' hr0
  have hin' := rowIn_mono hin (N' := jOf (F3g Crec P q).par e) (by omega)
  have := QUZx.zoneRun_rowI (n := n) (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0 hin'
    (QUFinP.hSm_Bg (Crec := Crec) P q γ hcp' hr0 L e j (QPLR.wL e ω))
  rw [hJ]
  exact this

theorem ctxG_F3g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) :
    CtxG (rowI (F3g Crec P q) par' γ L e n r) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro x hx b hb e'
    refine ⟨fun i => Fin.elim0 i.1, ?_⟩
    have : e' = I1WRun.ctxOut _ _ (fun i : ↥(clip 0 b.2.2.2 \ clip 0 b.2.2.1) => Fin.elim0 i.1) :=
      funext fun i => Fin.elim0 i.1
    rw [← this]
  · exact QPS3.ctxG_of_zoneRun _ (zoneRun_rowI_F3g P q hγ hcp hcp' hr0 hL0 hr)

end QRS3

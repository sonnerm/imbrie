import imbrie.QPBXTCWeightCoreStep
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTermsTag
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QUBxTree
import imbrie.QPBXTCWeightDefs
import imbrie.QPBXTCLinkRun
import imbrie.QPT2Cover

/-! # QPBXTCWeightCoreRun · CORE at `F3` (package W5)

Round QA (2026-12-08), package **W5** of `BX_workorder6_weight.md`; log `QP_WEIGHTCORE_log.md`.

**Theorem (`core_F3`).** For every `q`, every `γ` in the range of `F3 P q`:
`PrefixSharpStmt (F3 P q) γ → CoreStmt (F3 P q) γ K_st (8 K_st)`.

Route: induction along the canonical run (`inv_run`): the start (`inv_start`, every record and
positive atom is a strong leaf by `PrefixSharpStmt`, cut or not), then `QPBXTCWeightCoreStep.inv_step`
at every clock, with its facts discharged on the run of `F3` (`passFacts_F3`, `outFacts_F3`): soundness
of the transport (`toT_texCAt`, `forget_texAt`, `sound_exAt`), J0/J6 (`QUWt.wf_runAt`,
`QUWt.leafMaj_F3`), the residual norm (`PX.PW.norm_R_le'`), the crowd reserve
(`QPBXTCWeight.crowd_reserve` with `Γ = ε^{161}`, `ε ≤ δ_T`, `ε ≤ 1/2`, `P_g ≤ ⌊39 n/40⌋`), the cap
(`Weak.cap_mem`), masses = grades (`QUBxTreeRun.good_runTrees`), unitarity of `T`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXT QPBXTC QUBxTree
  QPBXTCWeight QPBXTCLink QPT2Cover

namespace QPBXTCWeightCore

open CEx

/-! ## Soundness of the connector-exposing transport -/

section Sound
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)

theorem ceval_eq_eval_forget (x : CEx L) : ceval x = Ex.eval (CEx.toT x).forget := rfl

theorem csound_ord (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    ceval ((texCAt F γ ω L j).ord i) = ((St F γ ω L j).ord.entry i).op := by
  rw [ceval_eq_eval_forget]
  have h1 : CEx.toT ((texCAt F γ ω L j).ord i) = (texAt F γ ω L j).ord i := by
    rw [← toT_texCAt]; rfl
  rw [h1]
  have h2 : ((texAt F γ ω L j).ord i).forget = (exAt F γ ω L j).ord i := by
    rw [← forget_texAt]; rfl
  rw [h2]
  exact eval_exAt_ord F γ ω L j i

theorem csound_pend (j : ℕ) (x : (St F γ ω L j).pend.idx) :
    ceval ((texCAt F γ ω L j).pend x) = ((St F γ ω L j).pend.entry x).op := by
  rw [ceval_eq_eval_forget]
  have h1 : CEx.toT ((texCAt F γ ω L j).pend x) = (texAt F γ ω L j).pend x := by
    rw [← toT_texCAt]; rfl
  rw [h1]
  have h2 : ((texAt F γ ω L j).pend x).forget = (exAt F γ ω L j).pend x := by
    rw [← forget_texAt]; rfl
  rw [h2]
  exact eval_exAt_pend F γ ω L j x

theorem csound_atom (j : ℕ) (a : (St F γ ω L j).aIdx) :
    ceval ((texCAt F γ ω L j).atom a) = ((St F γ ω L j).atom a).op := by
  rw [ceval_eq_eval_forget]
  have h1 : CEx.toT ((texCAt F γ ω L j).atom a) = (texAt F γ ω L j).atom a := by
    rw [← toT_texCAt]; rfl
  rw [h1]
  have h2 : ((texAt F γ ω L j).atom a).forget = (exAt F γ ω L j).atom a := by
    rw [← forget_texAt]; rfl
  rw [h2]
  exact eval_exAt_atom F γ ω L j a

theorem cres_eval (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    ceval (cresEx (F.Pr γ ω) j (texCAt F γ ω L j) i) = Weak.R (F.Pr γ ω) (St F γ ω L j) i := by
  have h0 := toT_cresEx (P := F.Pr γ ω) (j := j) (e := texCAt F γ ω L j)
    (atomSound_texCW _ _ _ _ _ _ j) i
  rw [ceval_eq_eval_forget, h0]
  have h1 : (texCAt F γ ω L j).toT = texAt F γ ω L j := toT_texCAt F γ ω L j
  rw [h1]
  have h2 : (tresEx (F.Pr γ ω) j (texAt F γ ω L j) i).forget =
      resEx (F.Pr γ ω) (texAt F γ ω L j).forget i := rfl
  rw [h2, forget_texAt]
  exact eval_resEx (sound_exAt F γ ω L j) i

end Sound

/-! ## Arithmetic at `F3` -/

section Arith

/-- `‖U‖ ≤ 1` for a unitary of `Op L`. -/
theorem norm_unitary_le {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) : ‖(U : Op L)‖ ≤ 1 :=
  (CStarRing.norm_coe_unitary (⟨U.1, U.2⟩ : unitary (Op L))).le

theorem norm_star_unitary_le {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) :
    ‖star (U : Op L)‖ ≤ 1 := by
  rw [norm_star]; exact norm_unitary_le U

/-- The prefix bound without `τ₀` is a strong leaf: `(Γε)^p (ε^κ)^{−(p−1)} ≤ Γ^p ε^{p − κ p}`. -/
theorem prefix_le {ε Γ κ : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ) (p : ℕ) :
    (Γ * ε) ^ p * ((ε ^ κ)⁻¹) ^ (p - 1) ≤ Γ ^ p * ε ^ ((p : ℝ) - κ * p) := by
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΓ p)
  have e1 : ((ε ^ κ)⁻¹) ^ (p - 1) = ε ^ (-(κ * ((p - 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_neg h0.le, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    ring_nf
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_add h0]
  apply Real.rpow_le_rpow_of_exponent_ge h0 h1
  have hp : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  nlinarith

/-- **A start leaf** (`note (leaf start X)`, cut or not) under the prefix bound without `τ₀` is a
strong leaf. -/
theorem start_ok {L : ℕ} {c : Ctx} (hc : c.Good) (K : ℝ) (cut : Note L → Bool) {m : Note L}
    {X : Op L} {α : ℝ} {p : ℕ} (q' : List ℕ) (hα : 0 ≤ α)
    (hX : ‖X‖ ≤ α * (c.Γ * c.ε) ^ p * ((c.ε ^ c.κ)⁻¹) ^ (p - 1)) :
    OK c q' (wCut K cut (.note m (.leaf .start X))) 0 α p := by
  have e1 : wCut K cut (.note m (.leaf .start X)) = ‖X‖ := by
    simp only [wCut]; split_ifs <;> rfl
  rw [e1]
  refine ok_strong hc q' 0 (norm_nonneg _) ?_
  have hpre := prefix_le hc.ε0 hc.ε1 hc.κ0 hc.Γ0.le p
  calc ‖X‖ ≤ α * ((c.Γ * c.ε) ^ p * ((c.ε ^ c.κ)⁻¹) ^ (p - 1)) := by
        rw [← mul_assoc]; exact hX
    _ ≤ α * (c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p)) := mul_le_mul_of_nonneg_left hpre hα
    _ = α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p) := by ring

/-- **The start, generically**: under the prefix bounds, the invariant holds at any start. -/
theorem inv_start_gen {L : ℕ} {c : Ctx} (hc : c.Good) (K : ℝ) (cut : Note L → Bool)
    (Cls : List ℕ → Prop) (Y0 : GState L)
    (hPo : ∀ x : Y0.st.ord.idx, ‖(Y0.st.ord.entry x).op‖ ≤ (Y0.st.ord.entry x).weight *
      (c.Γ * c.ε) ^ (Y0.st.ord.entry x).grade *
      ((c.ε ^ c.κ)⁻¹) ^ ((Y0.st.ord.entry x).grade - 1))
    (hPp : ∀ x : Y0.st.pend.idx, ‖(Y0.st.pend.entry x).op‖ ≤ (Y0.st.pend.entry x).weight *
      (c.Γ * c.ε) ^ (Y0.st.pend.entry x).grade *
      ((c.ε ^ c.κ)⁻¹) ^ ((Y0.st.pend.entry x).grade - 1))
    (hPa : ∀ a : Y0.st.aIdx, (Y0.st.atom a).IsPos →
      ‖(Y0.st.atom a).op‖ ≤ (Y0.st.atom a).weight * (c.Γ * c.ε) ^ (Y0.st.atom a).grade *
        ((c.ε ^ c.κ)⁻¹) ^ ((Y0.st.atom a).grade - 1))
    (hwo : ∀ x, 0 ≤ (Y0.st.ord.entry x).weight) (hwp : ∀ x, 0 ≤ (Y0.st.pend.entry x).weight)
    (hwa : ∀ a p y α I0, (Y0.st.atom a).kind = .pos p y α I0 → 0 ≤ α) :
    Inv c K cut Cls (startTrees Y0) (CExP.start Y0) := by
  refine ⟨fun i q' _ _ => ?_, fun x q' _ _ => ?_, fun a q' ha _ _ => ?_⟩
  · exact start_ok hc K cut q' (hwo i) (hPo i)
  · exact start_ok hc K cut q' (hwp x) (hPp x)
  · have hα : 0 ≤ (Y0.st.atom a).weight := by
      obtain ⟨p, y, α, I0, hk⟩ := ha
      unfold Atom.weight; rw [hk]; exact hwa a p y α I0 hk
    exact start_ok hc K cut q' hα (hPa a ha)

end Arith

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- The constants of CORE at `F3`. -/
def ctxF3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) : Ctx :=
  ⟨t, ρ, s, θ, ((QXFinal3.F3 P q).P γ).ε, ((QXFinal3.F3 P q).P γ).Γ, ((QXFinal3.F3 P q).P γ).κ,
    8 * QPBXTCStruct.Kst⟩

theorem Γ_F3 (γ : ℝ) :
    ((QXFinal3.F3 P q).P γ).Γ = ((QXFinal3.F3 P q).P γ).ε ^ (161 : ℕ) := by
  show ((QXFinal3.F3 P q).P γ).ε ^ ((162 : ℝ) - 1) = _
  rw [show (162 : ℝ) - 1 = ((161 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem Kst_pos : (0 : ℝ) < QPBXTCStruct.Kst := by norm_num [QPBXTCStruct.Kst]

theorem ctxF3_good (hγ : (QXFinal3.F3 P q).InRange γ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) :
    (ctxF3 P q γ t ρ s θ).Good := by
  have hε := QXFinal.eps_X hγ
  refine ⟨hε.1, hε.2, QPConstEx.κT_pos.le, ?_, ?_⟩
  · show 0 < ((QXFinal3.F3 P q).P γ).Γ
    rw [Γ_F3]; exact pow_pos hε.1 _
  · show (1 : ℝ) ≤ 8 * QPBXTCStruct.Kst
    norm_num [QPBXTCStruct.Kst]

/-- In the range of `F3`: `ε ≤ δ_aux` and `ε ≤ 1/2`. -/
theorem eps_le_F3 (hγ : (QXFinal3.F3 P q).InRange γ) :
    ((QXFinal3.F3 P q).P γ).ε ≤ QPConstEx.δT ∧ ((QXFinal3.F3 P q).P γ).ε ≤ 1 / 2 := by
  have h := QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)
  have hb1 := QPConstEx.εb_le_δT P.densityBound
  have hb2 := QPConstEx.εb_le_half P.densityBound
  exact ⟨(h.2.le.trans hb1), (h.2.le.trans hb2)⟩

variable (P q γ)

/-- **The facts before the pass, on the run of `F3`.** -/
theorem passFacts_F3 (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ} {cut : Note L → Bool}
    {Cls : List ℕ → Prop}
    (hI : Inv (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3 P q) γ ω L j) (texCAt (QXFinal3.F3 P q) γ ω L j)) :
    PassFacts (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls ((QXFinal3.F3 P q).Pr γ ω) j
      (runTrees (QXFinal3.F3 P q) γ ω L j) (texCAt (QXFinal3.F3 P q) γ ω L j) := by
  set F := QXFinal3.F3 P q
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hω L j
  have hG := QUWt.ginv_runAt h hω L j
  have hJ := QUWt.leafMaj_F3 hγ hω L j
  have hPv : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have hε := QXFinal.eps_X hγ
  have hεδ := eps_le_F3 hγ
  have hwA : ∀ a, 0 ≤ ((St F γ ω L j).atom a).weight := by
    intro a
    unfold Atom.weight
    rcases hk : ((St F γ ω L j).atom a).kind with src | ⟨p, x, α, I0⟩ | ⟨Kc, ρ'⟩
    · exact zero_le_one
    · exact (hX.j0.pos a p x α I0 hk).2.le
    · exact zero_le_one
  refine ⟨hI, onote_run _ _ _ _ _ _ j, csound_ord F γ ω L j, cres_eval F γ ω L j, ?_, ?_, ?_,
    fun i => (hX.j0.ord i).2.2.le, hwA, QPConstEx.δT_pos.le, QPConstEx.KshS_ge_one⟩
  · -- the residual norm
    intro i hi
    have hS := SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ
    exact PX.PW.norm_R_le' (F.Pr γ ω) ω 0 _ hPv hS hω hX hG.hist h.cinvt hi
  · -- the crowd reserve
    intro i hi hc
    set n := ((St F γ ω L j).ord.entry i).grade
    set R := Weak.reset (F.Pr γ ω) (St F γ ω L j) i
    set α := ((St F γ ω L j).ord.entry i).weight
    set ε := (F.P γ).ε
    have hsel : i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j) := (Finset.mem_filter.1 hi).1
    have hn : (F.Pr γ ω).a (St F γ ω L j).k ≤ n := (QUBxTreeRun.mem_sel _ hsel).1
    have hfl := Weak.reset_le_floor (F.Pr γ ω) (St F γ ω L j) hPv hc hn
    have hβ : (F.Pr γ ω).β = 39 / 40 := rfl
    rw [hβ] at hfl
    have h40 : 40 * R ≤ 39 * n := by
      have h1 : (R : ℝ) ≤ 39 / 40 * n :=
        (Nat.cast_le.2 hfl).trans (Nat.floor_le (by positivity))
      have h2 : (40 * R : ℝ) ≤ 39 * n := by linarith
      exact_mod_cast h2
    have hn1 : 1 ≤ n := (hX.j0.ord i).2.1
    have hd1 : 1 ≤ n - R := by omega
    have hRd : R ≤ 39 * (n - R) := by omega
    have hcr := crowd_reserve hε.1 hεδ.1 hεδ.2 hd1 hRd
    have hnR : R + (n - R) = n := by omega
    rw [hnR] at hcr
    have hop := hJ.1 i
    have hα : 0 ≤ α := (hX.j0.ord i).2.2.le
    show 2 * ‖((St F γ ω L j).ord.entry i).op‖ ≤
      QPConstEx.δT ^ (n - R) * α * (F.P γ).Γ ^ R * ε ^ R
    rw [Γ_F3]
    have hop' : ‖((St F γ ω L j).ord.entry i).op‖ ≤ α * (ε ^ 161) ^ n := by
      have := hop; unfold Params.M at this; rw [Γ_F3] at this; exact this
    calc 2 * ‖((St F γ ω L j).ord.entry i).op‖ ≤ α * (2 * (ε ^ 161) ^ n) := by nlinarith
      _ ≤ α * (QPConstEx.δT ^ (n - R) * (ε ^ 161) ^ R * ε ^ R) := mul_le_mul_of_nonneg_left hcr hα
      _ = QPConstEx.δT ^ (n - R) * α * (ε ^ 161) ^ R * ε ^ R := by ring
  · -- the cap
    intro a
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) a.1.1 a.1.2 := by
      unfold Weak.tM Params.M Weak.tWeight
      have hΓ : 0 < (F.Pr γ ω).Γ := (ctxF3_good hγ t ρ s θ).Γ0
      have hp : 0 ≤ (a.1.2.conns.map fun b => ((St F γ ω L j).atom b).weight).prod :=
        List.prod_nonneg fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hwA b
      have hK : (0 : ℝ) ≤ (F.Pr γ ω).Ksh := le_trans zero_le_one QPConstEx.KshS_ge_one
      have hδ : (0 : ℝ) ≤ (F.Pr γ ω).δaux := QPConstEx.δT_pos.le
      have hα := (hX.j0.ord a.1.1).2.2.le
      positivity
    have hc := Weak.cap_mem (F.Pr γ ω) (St F γ ω L j) a.1.1 a.1.2 hM
    rw [abs_of_nonneg hc.1]; exact hc.2

/-- **The facts after the step, on the run of `F3`.** -/
theorem outFacts_F3 (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) :
    OutFacts (ctxF3 P q γ t ρ s θ) ((QXFinal3.F3 P q).Pr γ ω) j
      (runTrees (QXFinal3.F3 P q) γ ω L j) (texCAt (QXFinal3.F3 P q) γ ω L j)
      (safeDataZ ((QXFinal3.F3 P q).Pr γ ω) (QXFinal3.F3 P q).par ((QXFinal3.F3 P q).D L)
        ((QXFinal3.F3 P q).gate γ ω L) ((QXFinal3.F3 P q).runAt γ ω L j).1
        ((QXFinal3.F3 P q).runAt γ ω L j).2) := by
  set F := QXFinal3.F3 P q
  have h := QXFinal.legal_X P.densityBound hγ
  have hJ := QUWt.leafMaj_F3 hγ hω L (j + 1)
  have hM := MassOK.of_good (QUBxTreeRun.good_runTrees h hω L (j + 1))
  refine ⟨csound_ord F γ ω L (j + 1), csound_pend F γ ω L (j + 1), csound_atom F γ ω L (j + 1),
    hJ.1, hJ.2.1, ?_, hM, norm_unitary_le _, norm_star_unitary_le _⟩
  intro x hx
  obtain ⟨p, y, α, I0, hk⟩ := hx
  have h1 := hJ.2.2.1 x p y α I0 hk
  unfold Atom.weight Atom.grade
  rw [hk]
  exact h1

omit P q γ in
theorem nε_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} :
    ((QXFinal3.F3 P q).n γ).ε = ((QXFinal3.F3 P q).P γ).ε := rfl

omit P q γ in
theorem nκ_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} :
    ((QXFinal3.F3 P q).n γ).κpre = ((QXFinal3.F3 P q).P γ).κ := rfl

omit P q γ in
theorem runTrees_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    runTrees F γ ω L 0 = startTrees (F.runAt γ ω L 0).1 := rfl

omit P q γ in
theorem texCAt_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    texCAt F γ ω L 0 = CExP.start (F.runAt γ ω L 0).1 := rfl

/-- **The start**: every record and positive atom of `St 0` is a strong leaf (`PrefixSharpStmt`),
whether its note is cut or not. -/
theorem inv_start (hγ : (QXFinal3.F3 P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3 P q) γ)
    {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ)
    (cut : Note L → Bool) (Cls : List ℕ → Prop) :
    Inv (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3 P q) γ ω L 0) (texCAt (QXFinal3.F3 P q) γ ω L 0) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hω L 0
  have hc := ctxF3_good hγ t ρ s θ
  obtain ⟨hPo, hPp, hPa⟩ := hP L ω hω
  rw [nε_F3, nκ_F3] at hPo hPp hPa
  rw [runTrees_zero, texCAt_zero]
  have hX' : WellFormed ((QXFinal3.F3 P q).Pr γ ω) ω 0 (St (QXFinal3.F3 P q) γ ω L 0) := hX
  have hwo : ∀ x, 0 ≤ ((St (QXFinal3.F3 P q) γ ω L 0).ord.entry x).weight :=
    fun i => (hX'.j0.ord i).2.2.le
  have hwp : ∀ x, 0 ≤ ((St (QXFinal3.F3 P q) γ ω L 0).pend.entry x).weight :=
    fun x => (hX'.j0.pend x).2.2.1.le
  have hwa : ∀ a p y α I0, ((St (QXFinal3.F3 P q) γ ω L 0).atom a).kind = .pos p y α I0 →
      0 ≤ α := fun a p y α I0 hk => (hX'.j0.pos a p y α I0 hk).2.le
  exact inv_start_gen hc QPBXTCStruct.Kst cut Cls
    ((QXFinal3.F3 P q).runAt γ ω L 0).1 hPo hPp hPa hwo hwp hwa

/-- **CORE along the run of `F3`**: the invariant at every clock. -/
theorem inv_run (hγ : (QXFinal3.F3 P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3 P q) γ)
    {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ)
    (cut : Note L → Bool) (Cls : List ℕ → Prop)
    (H : Hyp (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst Cls) :
    ∀ j, Inv (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3 P q) γ ω L j) (texCAt (QXFinal3.F3 P q) γ ω L j)
  | 0 => inv_start P q γ hγ hP hω t ρ s θ cut Cls
  | j + 1 => inv_step H (passFacts_F3 P q γ hγ hω j (inv_run hγ hP hω t ρ s θ cut Cls H j))
      (outFacts_F3 P q γ hγ hω j t ρ s θ)

/-- **CORE at `F3`** (W5): `PrefixSharpStmt → CoreStmt (F3 P q) γ K_st (8 K_st)`, every `q`, every
`γ` in range. -/
theorem core_F3 (hγ : (QXFinal3.F3 P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3 P q) γ) :
    CoreStmt (QXFinal3.F3 P q) γ QPBXTCStruct.Kst (8 * QPBXTCStruct.Kst) := by
  intro L ω hω _ j cut t Cls ρ s θ hCls hRes
  have H : Hyp (ctxF3 P q γ t ρ s θ) QPBXTCStruct.Kst Cls :=
    ⟨ctxF3_good hγ t ρ s θ, Kst_pos.le, rfl, hCls, hRes⟩
  have hI := inv_run P q γ hγ hP hω t ρ s θ cut Cls H j
  refine ⟨fun i q' hs h => ?_, fun x q' hs h => ?_, fun a q' ha hs h => ?_⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.ord i q' hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.pend x q' hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.atom a q' ha hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩

end F3

end QPBXTCWeightCore

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPBXTCWeightCore
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

def ctxF3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) : Ctx :=
  ⟨t, ρ, s, θ, ((QXFinal3.F3g Crec P q).P γ).ε, ((QXFinal3.F3g Crec P q).P γ).Γ, ((QXFinal3.F3g Crec P q).P γ).κ,
    8 * QPBXTCStruct.Kst⟩

end QPBXTCWeightCore
namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem Γ_F3g (γ : ℝ) :
    ((QXFinal3.F3g Crec P q).P γ).Γ = ((QXFinal3.F3g Crec P q).P γ).ε ^ (161 : ℕ) := by
  show ((QXFinal3.F3g Crec P q).P γ).ε ^ ((162 : ℝ) - 1) = _
  rw [show (162 : ℝ) - 1 = ((161 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem ctxF3_goodg (hγ : (QXFinal3.F3g Crec P q).InRange γ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) :
    (ctxF3g Crec P q γ t ρ s θ).Good := by
  have hε := QXFinal.eps_X hγ
  refine ⟨hε.1, hε.2, QPConstEx.κT_pos.le, ?_, ?_⟩
  · show 0 < ((QXFinal3.F3g Crec P q).P γ).Γ
    rw [(Γ_F3g (Crec := Crec))]; exact pow_pos hε.1 _
  · show (1 : ℝ) ≤ 8 * QPBXTCStruct.Kst
    norm_num [QPBXTCStruct.Kst]

theorem eps_le_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    ((QXFinal3.F3g Crec P q).P γ).ε ≤ QPConstEx.δT ∧ ((QXFinal3.F3g Crec P q).P γ).ε ≤ 1 / 2 := by
  have h := QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)
  have hb1 := QPConstEx.εb_le_δT P.densityBound
  have hb2 := QPConstEx.εb_le_half P.densityBound
  exact ⟨(h.2.le.trans hb1), (h.2.le.trans hb2)⟩

end QPBXTCWeightCore
namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
variable (P q γ)

theorem passFacts_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ} {cut : Note L → Bool}
    {Cls : List ℕ → Prop}
    (hI : Inv (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3g Crec P q) γ ω L j) (texCAt (QXFinal3.F3g Crec P q) γ ω L j)) :
    PassFacts (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls ((QXFinal3.F3g Crec P q).Pr γ ω) j
      (runTrees (QXFinal3.F3g Crec P q) γ ω L j) (texCAt (QXFinal3.F3g Crec P q) γ ω L j) := by
  set F := (QXFinal3.F3g Crec) P q
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hω L j
  have hG := QUWt.ginv_runAt h hω L j
  have hJ := QUWt.leafMaj_F3g hγ hω L j
  have hPv : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have hε := QXFinal.eps_X hγ
  have hεδ := eps_le_F3g hγ
  have hwA : ∀ a, 0 ≤ ((St F γ ω L j).atom a).weight := by
    intro a
    unfold Atom.weight
    rcases hk : ((St F γ ω L j).atom a).kind with src | ⟨p, x, α, I0⟩ | ⟨Kc, ρ'⟩
    · exact zero_le_one
    · exact (hX.j0.pos a p x α I0 hk).2.le
    · exact zero_le_one
  refine ⟨hI, onote_run _ _ _ _ _ _ j, csound_ord F γ ω L j, cres_eval F γ ω L j, ?_, ?_, ?_,
    fun i => (hX.j0.ord i).2.2.le, hwA, QPConstEx.δT_pos.le, QPConstEx.KshS_ge_one⟩
  · -- the residual norm
    intro i hi
    have hS := SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ
    exact PX.PW.norm_R_le' (F.Pr γ ω) ω 0 _ hPv hS hω hX hG.hist h.cinvt hi
  · -- the crowd reserve
    intro i hi hc
    set n := ((St F γ ω L j).ord.entry i).grade
    set R := Weak.reset (F.Pr γ ω) (St F γ ω L j) i
    set α := ((St F γ ω L j).ord.entry i).weight
    set ε := (F.P γ).ε
    have hsel : i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j) := (Finset.mem_filter.1 hi).1
    have hn : (F.Pr γ ω).a (St F γ ω L j).k ≤ n := (QUBxTreeRun.mem_sel _ hsel).1
    have hfl := Weak.reset_le_floor (F.Pr γ ω) (St F γ ω L j) hPv hc hn
    have hβ : (F.Pr γ ω).β = 39 / 40 := rfl
    rw [hβ] at hfl
    have h40 : 40 * R ≤ 39 * n := by
      have h1 : (R : ℝ) ≤ 39 / 40 * n :=
        (Nat.cast_le.2 hfl).trans (Nat.floor_le (by positivity))
      have h2 : (40 * R : ℝ) ≤ 39 * n := by linarith
      exact_mod_cast h2
    have hn1 : 1 ≤ n := (hX.j0.ord i).2.1
    have hd1 : 1 ≤ n - R := by omega
    have hRd : R ≤ 39 * (n - R) := by omega
    have hcr := crowd_reserve hε.1 hεδ.1 hεδ.2 hd1 hRd
    have hnR : R + (n - R) = n := by omega
    rw [hnR] at hcr
    have hop := hJ.1 i
    have hα : 0 ≤ α := (hX.j0.ord i).2.2.le
    show 2 * ‖((St F γ ω L j).ord.entry i).op‖ ≤
      QPConstEx.δT ^ (n - R) * α * (F.P γ).Γ ^ R * ε ^ R
    rw [(Γ_F3g (Crec := Crec))]
    have hop' : ‖((St F γ ω L j).ord.entry i).op‖ ≤ α * (ε ^ 161) ^ n := by
      have := hop; unfold Params.M at this; rw [(Γ_F3g (Crec := Crec))] at this; exact this
    calc 2 * ‖((St F γ ω L j).ord.entry i).op‖ ≤ α * (2 * (ε ^ 161) ^ n) := by nlinarith
      _ ≤ α * (QPConstEx.δT ^ (n - R) * (ε ^ 161) ^ R * ε ^ R) := mul_le_mul_of_nonneg_left hcr hα
      _ = QPConstEx.δT ^ (n - R) * α * (ε ^ 161) ^ R * ε ^ R := by ring
  · -- the cap
    intro a
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) a.1.1 a.1.2 := by
      unfold Weak.tM Params.M Weak.tWeight
      have hΓ : 0 < (F.Pr γ ω).Γ := (ctxF3_goodg hγ t ρ s θ).Γ0
      have hp : 0 ≤ (a.1.2.conns.map fun b => ((St F γ ω L j).atom b).weight).prod :=
        List.prod_nonneg fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hwA b
      have hK : (0 : ℝ) ≤ (F.Pr γ ω).Ksh := le_trans zero_le_one QPConstEx.KshS_ge_one
      have hδ : (0 : ℝ) ≤ (F.Pr γ ω).δaux := QPConstEx.δT_pos.le
      have hα := (hX.j0.ord a.1.1).2.2.le
      positivity
    have hc := Weak.cap_mem (F.Pr γ ω) (St F γ ω L j) a.1.1 a.1.2 hM
    rw [abs_of_nonneg hc.1]; exact hc.2

theorem outFacts_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) :
    OutFacts (ctxF3g Crec P q γ t ρ s θ) ((QXFinal3.F3g Crec P q).Pr γ ω) j
      (runTrees (QXFinal3.F3g Crec P q) γ ω L j) (texCAt (QXFinal3.F3g Crec P q) γ ω L j)
      (safeDataZ ((QXFinal3.F3g Crec P q).Pr γ ω) (QXFinal3.F3g Crec P q).par ((QXFinal3.F3g Crec P q).D L)
        ((QXFinal3.F3g Crec P q).gate γ ω L) ((QXFinal3.F3g Crec P q).runAt γ ω L j).1
        ((QXFinal3.F3g Crec P q).runAt γ ω L j).2) := by
  set F := (QXFinal3.F3g Crec) P q
  have h := QXFinal.legal_X P.densityBound hγ
  have hJ := QUWt.leafMaj_F3g hγ hω L (j + 1)
  have hM := MassOK.of_good (QUBxTreeRun.good_runTrees h hω L (j + 1))
  refine ⟨csound_ord F γ ω L (j + 1), csound_pend F γ ω L (j + 1), csound_atom F γ ω L (j + 1),
    hJ.1, hJ.2.1, ?_, hM, norm_unitary_le _, norm_star_unitary_le _⟩
  intro x hx
  obtain ⟨p, y, α, I0, hk⟩ := hx
  have h1 := hJ.2.2.1 x p y α I0 hk
  unfold Atom.weight Atom.grade
  rw [hk]
  exact h1

end QPBXTCWeightCore
namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
variable (P q γ)
omit P q γ in

theorem nε_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} :
    ((QXFinal3.F3g Crec P q).n γ).ε = ((QXFinal3.F3g Crec P q).P γ).ε := rfl

end QPBXTCWeightCore
namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
variable (P q γ)
omit P q γ in
theorem nκ_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} :
    ((QXFinal3.F3g Crec P q).n γ).κpre = ((QXFinal3.F3g Crec P q).P γ).κ := rfl

end QPBXTCWeightCore
namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
variable (P q γ)
theorem inv_startg (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3g Crec P q) γ)
    {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ)
    (cut : Note L → Bool) (Cls : List ℕ → Prop) :
    Inv (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3g Crec P q) γ ω L 0) (texCAt (QXFinal3.F3g Crec P q) γ ω L 0) := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hω L 0
  have hc := ctxF3_goodg hγ t ρ s θ
  obtain ⟨hPo, hPp, hPa⟩ := hP L ω hω
  rw [(nε_F3g (Crec := Crec)), (nκ_F3g (Crec := Crec))] at hPo hPp hPa
  rw [runTrees_zero, texCAt_zero]
  have hX' : WellFormed ((QXFinal3.F3g Crec P q).Pr γ ω) ω 0 (St (QXFinal3.F3g Crec P q) γ ω L 0) := hX
  have hwo : ∀ x, 0 ≤ ((St (QXFinal3.F3g Crec P q) γ ω L 0).ord.entry x).weight :=
    fun i => (hX'.j0.ord i).2.2.le
  have hwp : ∀ x, 0 ≤ ((St (QXFinal3.F3g Crec P q) γ ω L 0).pend.entry x).weight :=
    fun x => (hX'.j0.pend x).2.2.1.le
  have hwa : ∀ a p y α I0, ((St (QXFinal3.F3g Crec P q) γ ω L 0).atom a).kind = .pos p y α I0 →
      0 ≤ α := fun a p y α I0 hk => (hX'.j0.pos a p y α I0 hk).2.le
  exact inv_start_gen hc QPBXTCStruct.Kst cut Cls
    ((QXFinal3.F3g Crec P q).runAt γ ω L 0).1 hPo hPp hPa hwo hwp hwa

theorem inv_rung (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3g Crec P q) γ)
    {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ)
    (cut : Note L → Bool) (Cls : List ℕ → Prop)
    (H : Hyp (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst Cls) :
    ∀ j, Inv (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst cut Cls
      (runTrees (QXFinal3.F3g Crec P q) γ ω L j) (texCAt (QXFinal3.F3g Crec P q) γ ω L j)
  | 0 => inv_startg P q γ hγ hP hω t ρ s θ cut Cls
  | j + 1 => inv_step H (passFacts_F3g P q γ hγ hω j (inv_rung hγ hP hω t ρ s θ cut Cls H j))
      (outFacts_F3g P q γ hγ hω j t ρ s θ)

theorem core_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hP : PrefixSharpStmt (QXFinal3.F3g Crec P q) γ) :
    CoreStmt (QXFinal3.F3g Crec P q) γ QPBXTCStruct.Kst (8 * QPBXTCStruct.Kst) := by
  intro L ω hω _ j cut t Cls ρ s θ hCls hRes
  have H : Hyp (ctxF3g Crec P q γ t ρ s θ) QPBXTCStruct.Kst Cls :=
    ⟨ctxF3_goodg hγ t ρ s θ, Kst_pos.le, rfl, hCls, hRes⟩
  have hI := inv_rung P q γ hγ hP hω t ρ s θ cut Cls H j
  refine ⟨fun i q' hs h => ?_, fun x q' hs h => ?_, fun a q' ha hs h => ?_⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.ord i q' hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.pend x q' hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩
  · obtain ⟨Fs, h1, h2, h3⟩ := hI.atom a q' ha hs h
    exact ⟨Fs, ⟨h1, h2⟩, h3⟩

end QPBXTCWeightCore

import imbrie.QPBXTCWeightDefs
import imbrie.QPBXYPre
import imbrie.QPRun

/-! # QPBXTCWeightLeafPre · W2 of the re-frozen WEIGHT: the start's leaves are strong without `τ₀`

Round QA (2026-12-08), package W2 of `BX_workorder6_weight.md`. Log: `QP_WEIGHTLEAF_log.md`.

**Target.** `QPBXTCWeight.PrefixSharpStmt F γ`: every ordinary record, pending record and positive
atom of the start obeys `‖op‖ ≤ α (Γε)^p (ε^{κ_pre})^{−(p−1)}`.

**Proved as frozen** (`prefixSharp_F3`: every `q`, every `γ` in range; general form
`prefixSharp_of`: `0 < ε`, the prefix's `ε` is the rule's, `0 ≤ χ ≤ 1`). Risk R2 does not occur.
The three parts all come from Proposition P2 of the prefix (`I1YP2`), per record, with the
syntactic weights of the roster names (BT §3.3), which are the start's `weight` fields (definitional,
as in `I1YInvA.y_j6`):
* ordinary records: (c) `ordTermY_bound`, `amp ≤ α (t/C)(Cγ/t)^p |Γ_z|` (as `QPBXYPre.prefixStrong_of`,
  here at `τ = 1`, `C_pre = 0`);
* positive atoms (the live diagonal records `posTermY`; the bare atoms are not positive): (c)
  `posTermY_bound`, the same form;
* pending records (`pendTermY`): (p) `pendTermY_bound`, `amp ≤ α c₁ (t/C)(Cγ/t)^p` on the unit box,
  with `c₁ ≥ sup |1 − χ|`.
With `C = c₁ = 1` (the paper's cutoff `0 ≤ χ ≤ 1`, which is `F3`'s `Cutoff.witness`) and `γ = Γ ε`:
`(t/C)(Cγ/t)^p = (Γε)^p t^{−(p−1)}`, which is the frozen right side. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPBXTCWeightLeaf

/-- The P2 shape at `C = 1` against the sharp form: `w (t (g/t)^p a) ≤ w g^p (t⁻¹)^{p−1}` for
`a ≤ 1`, `p ≥ 1`. -/
theorem p2_le_sharp {w t g a : ℝ} {p : ℕ} (hw : 0 ≤ w) (ht : 0 < t) (hg : 0 ≤ g) (ha1 : a ≤ 1)
    (hp : 1 ≤ p) : w * (t / 1 * (1 * g / t) ^ p * a) ≤ w * g ^ p * (t⁻¹) ^ (p - 1) := by
  have h := QPBXYPre.p2_le_strong (C := 1) (τ := 1) (Cpre := 0) hw ht le_rfl hg ha1 one_pos le_rfl
    (by simp) le_rfl hp
  simpa using h

section Gen
variable {F : RuleFam} {γ : ℝ}

/-- **PREFIX-S1 for any rule family** with `0 < ε`, the prefix's `ε` that of the rule, and a cutoff
with `0 ≤ χ ≤ 1`. -/
theorem prefixSharp_of (hε : 0 < (F.P γ).ε) (hnε : (F.n γ).ε = (F.P γ).ε)
    (hχ0 : ∀ u, 0 ≤ (F.P γ).χ.χ u) (hχ1 : ∀ u, (F.P γ).χ.χ u ≤ 1) :
    QPBXTCWeight.PrefixSharpStmt F γ := by
  intro L ω hU
  rw [QPBXYPre.st_zero]
  have hPε : (F.Pr γ ω).ε = (F.P γ).ε := rfl
  set t := (F.n γ).ε ^ (F.n γ).κpre with htdef
  have ht : 0 < t := by rw [htdef, hnε]; exact Real.rpow_pos_of_pos hε _
  have hg : 0 < (F.Pr γ ω).γ := by
    show 0 < (F.Pr γ ω).ε ^ (F.Pr γ ω).B
    rw [hPε]; exact Real.rpow_pos_of_pos hε _
  have hcon : I1YP2.Consts (F.Pr γ ω).χ (F.n γ) (F.Pr γ ω).γ t 1 1 :=
    { g_pos := hg
      t_eq := rfl
      t_pos := ht
      C_pos := one_pos
      prof := fun u => by
        change |(F.P γ).χ.χ u| ≤ 1
        rw [abs_le]; exact ⟨by linarith [hχ0 u], hχ1 u⟩
      res := fun u => by
        change |1 - (F.P γ).χ.χ u| ≤ 1
        rw [abs_le]; exact ⟨by linarith [hχ1 u], by linarith [hχ0 u]⟩ }
  have hγe : (F.Pr γ ω).γ = (F.P γ).Γ * (F.P γ).ε :=
    I1YP2.gamma_eq (F.Pr γ ω) (by rw [hPε]; exact hε)
  refine ⟨fun x => ?_, fun q => ?_, fun a ha => ?_⟩
  · -- ordinary records: P2 (c)
    obtain ⟨hw, z, -, hb⟩ := I1YP2.ordTermY_bound (F.Pr γ ω) (F.n γ) ω 0 L hcon x.1
    have hdeg := (I1YInvA.ord_metaY (F.Pr γ ω) (F.n γ) ω 0 L x.1).1
    have hpos : 1 ≤ (I1ZDefs.ordRT _ x.1).deg := by
      rw [hdeg]; exact (I1YDefs.ordTermY (F.Pr γ ω) (F.n γ) ω 0 L x.1).positive
    rw [← hdeg] at hb
    have hwr : (0 : ℝ) ≤ ((I1ZDefs.ordRT _ x.1).wt : ℝ) := by exact_mod_cast hw
    have key := p2_le_sharp (a := |transverse ω (0 + z)|) hwr ht hg.le (hU.1 _) hpos
    rw [hγe] at key hb
    show ‖(I1YDefs.ordTermY (F.Pr γ ω) (F.n γ) ω 0 L x.1).value‖ ≤
      ((I1ZDefs.ordRT _ x.1).wt : ℝ) * ((F.P γ).Γ * (F.P γ).ε) ^ (I1ZDefs.ordRT _ x.1).deg *
        (t⁻¹) ^ ((I1ZDefs.ordRT _ x.1).deg - 1)
    exact (I1YP2.norm_le_amp _).trans (hb.trans key)
  · -- pending records: P2 (p), with `c₁ = 1`
    obtain ⟨hw, hb⟩ := I1YP2.pendTermY_bound (F.Pr γ ω) (F.n γ) ω 0 L hcon hU.1 q.1
    have hdeg := (I1YInvA.pend_metaY (F.Pr γ ω) (F.n γ) ω 0 L q.1).1
    have hpos : 1 ≤ (I1ZDefs.pendRT _ q.1).deg := by
      rw [hdeg]; exact (I1YDefs.pendTermY (F.Pr γ ω) (F.n γ) ω 0 L q.1).positive
    rw [← hdeg] at hb
    have hwr : (0 : ℝ) ≤ ((I1ZDefs.pendRT _ q.1).wt : ℝ) := by exact_mod_cast hw
    have key := p2_le_sharp (a := 1) hwr ht hg.le le_rfl hpos
    rw [hγe] at key hb
    have e : ((I1ZDefs.pendRT _ q.1).wt : ℝ) * (1 * (t / 1) *
        (1 * ((F.P γ).Γ * (F.P γ).ε) / t) ^ (I1ZDefs.pendRT _ q.1).deg) =
        ((I1ZDefs.pendRT _ q.1).wt : ℝ) * (t / 1 *
        (1 * ((F.P γ).Γ * (F.P γ).ε) / t) ^ (I1ZDefs.pendRT _ q.1).deg * 1) := by ring
    rw [e] at hb
    show ‖(I1YDefs.pendTermY (F.Pr γ ω) (F.n γ) ω 0 L q.1).value‖ ≤
      ((I1ZDefs.pendRT _ q.1).wt : ℝ) * ((F.P γ).Γ * (F.P γ).ε) ^ (I1ZDefs.pendRT _ q.1).deg *
        (t⁻¹) ^ ((I1ZDefs.pendRT _ q.1).deg - 1)
    exact (I1YP2.norm_le_amp _).trans (hb.trans key)
  · -- positive atoms: the live diagonal records, P2 (c); the bare atoms are not positive
    rcases a with b | i
    · obtain ⟨p, x, α, I0, hk⟩ := ha
      change AtomKind.bare b = AtomKind.pos p x α I0 at hk
      cases hk
    · obtain ⟨hw, z, -, hb⟩ := I1YP2.posTermY_bound (F.Pr γ ω) (F.n γ) ω 0 L hcon i.1
      have hdeg := (I1YInvA.pos_metaY (F.Pr γ ω) (F.n γ) ω 0 L i.1).1
      have hpos : 1 ≤ (I1ZDefs.posRT _ i.1).deg := by
        rw [hdeg]; exact (I1YDefs.posTermY (F.Pr γ ω) (F.n γ) ω 0 L i.1).positive
      rw [← hdeg] at hb
      have hwr : (0 : ℝ) ≤ ((I1ZDefs.posRT _ i.1).wt : ℝ) := by exact_mod_cast hw
      have key := p2_le_sharp (a := |transverse ω (0 + z)|) hwr ht hg.le (hU.1 _) hpos
      rw [hγe] at key hb
      show ‖(I1YDefs.posTermY (F.Pr γ ω) (F.n γ) ω 0 L i.1).value‖ ≤
        ((I1ZDefs.posRT _ i.1).wt : ℝ) * ((F.P γ).Γ * (F.P γ).ε) ^ (I1ZDefs.posRT _ i.1).deg *
          (t⁻¹) ^ ((I1ZDefs.posRT _ i.1).deg - 1)
      exact (I1YP2.norm_le_amp _).trans (hb.trans key)

end Gen

/-- **W2 at `F3`**: `PrefixSharpStmt (F3 P q) γ` for every `q` and every `γ` in range. -/
theorem prefixSharp_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) : QPBXTCWeight.PrefixSharpStmt (QXFinal3.F3 P q) γ := by
  have hε := QXFinal.eps_X hγ
  refine prefixSharp_of hε.1 rfl (fun u => ?_) (fun u => ?_)
  · show 0 ≤ Real.smoothTransition (u ^ 2 - 1)
    exact Real.smoothTransition.nonneg _
  · show Real.smoothTransition (u ^ 2 - 1) ≤ 1
    exact Real.smoothTransition.le_one _

end QPBXTCWeightLeaf

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPBXTCWeightLeaf
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem prefixSharp_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) : QPBXTCWeight.PrefixSharpStmt (QXFinal3.F3g Crec P q) γ := by
  have hε := QXFinal.eps_X hγ
  refine prefixSharp_of hε.1 rfl (fun u => ?_) (fun u => ?_)
  · show 0 ≤ Real.smoothTransition (u ^ 2 - 1)
    exact Real.smoothTransition.nonneg _
  · show Real.smoothTransition (u ^ 2 - 1) ≤ 1
    exact Real.smoothTransition.le_one _

end QPBXTCWeightLeaf

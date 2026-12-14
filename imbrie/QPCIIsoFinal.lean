import imbrie.QPCIIsoOwn
import imbrie.QPCIIsoLen
import imbrie.QPCIIsoCand
import imbrie.QPRaise
import imbrie.QPCIRegFinal
import imbrie.QXFinal

/-! # QPCIIsoFinal (package ISO): `IsoHyp` at the run and at FIN's family

Round QA (2026-12-07), package **ISO**. Log: `QP_ISO_log.md`.

* **`isoHyp_run`**: `IsoHyp F γ` from `LegalRunHyp` and the constant inequality
  `G + C_org ≤ A` (`C_org = (4/3)(10 s + G/q₋) q₊`, `RegParams.Corg`; CP2 (C-isoJ) in the form
  `A ≥ G + C_org`).
* **`isoHyp_FX`**: `IsoHyp (FX ρ0 εx) γ` for every `γ` in range (`G + C_org ≈ 614 ≤ 10^16`).
* `scene_FX_iso`, `scene_FX_all_iso`: `QPCI.Scene` at FIN's family without the hypothesis `IsoHyp`.

Route (CP2 §6.3, with the repair of the quantification of `TestCtx`, log §2): suppose a pending
record `q` of grade `< b`, with `I_o ⊄ C`, whose extent meets `S_B ∩ Λ`, is nonzero.
1. Its origin is live (`PendInter.live`) and nonzero at creation (`PendInter.zero`), hence an origin
   `e` of the register after G1 with `I_o = clip e.iv` (`ocohZ`), and by (O) after G1
   (`originOK_g1`) `e.iv` lies in a waiting interval `w0` of the register after G1.
2. The raise `C` is re-derived from the log at a reachable `R1*` with forward coverage
   (`raise_of_log_fwd`); `w0.iv ⊆ w.iv` for some waiting `w` of `R1*`; `w.iv ≠ C` since `I_o ⊄ C`.
3. `R1*.cand C = .ok B*` (A6) and `B* = B` (`cand_ok_unique`: same cells and cores as the `R1` of
   the context), so the c1 test of `R1*` gives `gap(B, w) > ⌊A a^ρ⌋` (`PP.A4d.cand_closed`).
4. But `I_o` and a point of `S_B` lie in the extent, which lies in a union of cells of length
   `≤ C_org a` (`extent_len`, CP2 (19)); `B ⊆ S_B`, `|S_B| ≤ G a` (`PP.A4d.guard_facts`); so
   `gap(B, w) ≤ |S_B| + |I| ≤ (G + C_org) a ≤ A a ≤ A a^ρ`. Contradiction. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open PX PX.RS QPRaise

namespace QPCI.Iso

open QPCI.Reg

variable {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-- The integer core of step 4: a point `x` of `w` and a point `y` of `S ⊇ B`, both in `I`, put
`w` within `|I| + |S|` of `B`. -/
theorem gap_le_of_points (B S I w : PP.Iv) (hBS : B.Sub S) (x y : ℤ)
    (hxw : w.lo ≤ x ∧ x ≤ w.hi) (hxI : I.lo ≤ x ∧ x ≤ I.hi) (hyI : I.lo ≤ y ∧ y ≤ I.hi)
    (hyS : S.lo ≤ y ∧ y ≤ S.hi) : B.gap w ≤ I.len + S.len := by
  unfold PP.Iv.gap PP.Iv.len
  unfold PP.Iv.Sub at hBS
  have := B.le
  omega

/-- **`IsoHyp` at the run** (CP2 §6.3, isolation), from `LegalRunHyp` and `G + C_org ≤ A`. -/
theorem isoHyp_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) : IsoHyp F γ := by
  constructor
  intro L ω j C B R1 hat q hgr hnot hmeet
  obtain ⟨hω, -, hlog, hI1, -, -, -, hB1, -⟩ := hat
  by_contra hop
  have hinv := QPFacts.run_inv h hω L j
  have hWF : PP.WFReg F.par j (F.runAt γ ω L j).2 := hinv.2.2
  have hp := QPCI.passZ_pendInter h hω L j
  -- 1. the origin and its waiting interval after G1
  have hnz : ((passZ F γ ω L j).ori q).nz = true := by
    cases hz : ((passZ F γ ω L j).ori q).nz
    · exact absurd (hp.zero q hz) hop
    · rfl
  obtain ⟨hne, e, he, hel, hen, hIe⟩ :=
    ocohZ (F.Pr γ ω) (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 hinv.2.1 hp
      ((passZ F γ ω L j).orig q) (hp.live q) hnz
  have hIe' : ((passZ F γ ω L j).ori q).I = clip L e.iv := hIe
  have hO := originOK_g1 (cfgS F j) (F.runAt γ ω L j).2 (orc F γ ω L j).seeds hWF.o
  obtain ⟨w0, hw0, hsub0⟩ := hO e he hel hen
  -- 2. the raise at a reachable register with forward coverage
  have h' : PP.Event.raise C ∈ (PP.strongRegLog (cfg F.par (F.runAt γ ω L j).1.st.k)
      (orc F γ ω L j) (F.runAt γ ω L j).2).2 := hlog
  rw [QPKeys.clock] at h'
  obtain ⟨R2, ⟨hI2, hF2⟩, hr2⟩ := raise_of_log_fwd _ _ _ C h'
  obtain ⟨hCP, ⟨U, hU, hUC, -⟩, -, -⟩ := PP.A6_raise _ _ R2 _ C hr2
  obtain ⟨B2, hB2⟩ := hCP.1 U hU
  rw [hUC] at hB2
  -- 3. the same candidate
  have hBB : B = B2 := cand_ok_unique (cfgS F j) (hI1.1.trans hI2.1.symm)
    (hI1.2.1.trans hI2.2.1.symm) C B B2 hB1 hB2
  subst hBB
  obtain ⟨w, hw, hsub⟩ := hF2 w0 hw0
  have hew : e.iv.Sub w.iv := PP.A2.sub_trans hsub0 hsub
  have hwC : w.iv ≠ C := by
    intro heq
    apply hnot
    rw [hIe']
    exact clip_mono (heq ▸ hew)
  have hcl := (PP.A4d.cand_closed (cfgS F j) R2 C B hB2).2 w hw hwC
  apply hcl
  -- 4. the length bound
  obtain ⟨I, -, hsubI, hlenI⟩ := extent_len h hω L j q hgr
  have hcells : R2.cells = (F.runAt γ ω L j).2.cells := hI2.1
  have hd : R2.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hcells]; exact hWF.cells_disjoint
  obtain ⟨-, hq⟩ := (PP.A5c.cand_loop _ R2 hd C).1 B hB2
  rw [hcells] at hq
  obtain ⟨hBS, hlenS, -, -⟩ := PP.A4d.guard_facts F.par j (F.runAt γ ω L j).2 hWF
    (orc F γ ω L j) ((runExtra_of_legal h).adm L ω hω j) B hq
  have hS : (orc F γ ω L j).guard B = guardS F γ ω L j B := rfl
  rw [hS] at hBS hlenS
  -- the points
  obtain ⟨y, hy⟩ := hmeet
  rw [Finset.mem_inter] at hy
  obtain ⟨x, hx⟩ := hne
  have hxb := hp.p2.sub q hx
  have hxe : x ∈ clip L e.iv := by rw [← hIe]; exact hx
  have hxe' := mem_clip.1 hxe
  have hxI := mem_clip.1 (hsubI hxb)
  have hyI := mem_clip.1 (hsubI hy.1)
  have hyS := mem_clip.1 hy.2
  have hgapZ := gap_le_of_points B (guardS F γ ω L j B) I w.iv hBS x y
    ⟨le_trans hew.1 hxe'.1, le_trans hxe'.2 hew.2⟩ hxI hyI hyS
  -- the constants
  show B.gap w.iv ≤ ⌊F.par.A * ((F.par.a (j + 1) : ℕ) : ℝ) ^ F.par.p⌋₊
  apply Nat.le_floor
  have ha1 : (1 : ℝ) ≤ F.par.a (j + 1) := by exact_mod_cast F.par.a_pos (j + 1)
  have hapow : (F.par.a (j + 1) : ℝ) ≤ (F.par.a (j + 1) : ℝ) ^ F.par.p := by
    conv_lhs => rw [← Real.rpow_one (F.par.a (j + 1) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 F.par.p_gt.le
  have hA0 : 0 ≤ F.par.A := by have := F.par.A_gt; have := PP.A5Constants.G_pos F.par; linarith
  have hg : (B.gap w.iv : ℝ) ≤ I.len + (guardS F γ ω L j B).len := by exact_mod_cast hgapZ
  calc (B.gap w.iv : ℝ) ≤ I.len + (guardS F γ ω L j B).len := hg
    _ ≤ F.par.Corg * F.par.a (j + 1) + F.par.G * F.par.a (j + 1) := add_le_add hlenI hlenS
    _ = (F.par.G + F.par.Corg) * F.par.a (j + 1) := by ring
    _ ≤ F.par.A * F.par.a (j + 1) := mul_le_mul_of_nonneg_right hA (by linarith)
    _ ≤ F.par.A * (F.par.a (j + 1) : ℝ) ^ F.par.p := mul_le_mul_of_nonneg_left hapow hA0

/-! ## FIN's family -/

open QXFinal

/-- `G + C_org ≤ A` at T\*'s register: `216 + (4/3)(30 + 216/(17/10))(19/10) ≈ 614 ≤ 10^16`. -/
theorem iso_const_T : QPConstEx.parT.G + QPConstEx.parT.Corg ≤ QPConstEx.parT.A := by
  unfold PP.RegParams.Corg
  norm_num [QPConstEx.parT, PP.sCells]

/-- **`IsoHyp` at FIN's family**, every `γ` in range. -/
theorem isoHyp_FX (ρ0 : ℝ≥0) {εx γ : ℝ} (hγ : (FX ρ0 εx).InRange γ) : IsoHyp (FX ρ0 εx) γ :=
  isoHyp_run (legal_X ρ0 hγ) iso_const_T

/-- **`QPCI.Scene` at FIN's family**, `IsoHyp` discharged. -/
theorem scene_FX_iso (ρ0 : ℝ≥0) {S εx γ : ℝ} (hS : 0 ≤ S) (hx : 0 < εx)
    (hxc : εx ≤ QPConstExCI.εCI S CremX) (hγ : (FX ρ0 εx).InRange γ) :
    QPCI.Scene (FX ρ0 εx) γ (QPConstExCI.cT S CremX (QPConstEx.epsOf γ)) :=
  scene_FX ρ0 hS hx hxc hγ (isoHyp_FX ρ0 hγ)

/-- `scene_FX_iso` under CONST3's cut. -/
theorem scene_FX_all_iso (ρ0 : ℝ≥0) {S εx γ : ℝ} (hS : 0 ≤ S) (hx : 0 < εx)
    (hxc : εx ≤ QPConstExRate.εAll ρ0 S CremX) (hγ : (FX ρ0 εx).InRange γ) :
    QPCI.Scene (FX ρ0 εx) γ (QPConstExCI.cT S CremX (QPConstEx.epsOf γ)) :=
  scene_FX_all ρ0 hS hx hxc hγ (isoHyp_FX ρ0 hγ)

end QPCI.Iso

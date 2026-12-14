import imbrie.QPBXMEx
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCWeightCoreRun
import imbrie.QPBXTCWeightDefs
import imbrie.QPBXTermsC
import imbrie.QPBXTermsTag
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QUTreeF3

/-! # QPBXTCWeightCoreFin · the headline `weight0_F3O` (package W6)

Round QA (2026-12-08), package **W6** of `BX_workorder6_weight.md`; log `QP_WEIGHTCORE_log.md`.

* `weight0_F3O_of_core`: the work-order signature (inputs `SpineStmt`, `CoincStmt (2/3)`,
  `WNEqStmt`, `ResOneCellStmt`, `CoreStmt … K_st (8 K_st)`).
* `weight0_F3O`: the same with `CoreStmt` discharged by `QPBXTCWeightCore.core_F3`, i.e. with
  `PrefixSharpStmt` in place of `CoreStmt`.
* `cw_le_16`: `C_w = (1/8 + 1/40) log (8 K_st) + 1 ≤ 16`.

Route (work order §3): `WNEqStmt` turns `wN` of every surviving labeling into `wCut` of the root
`rootC … 1 i t`; the root splits as `2^{n_c} (1·K_st) · 2 wCut(ord i) · Π ‖C‖`; CORE at `q = []`,
`t = rootT` (TL from `treeLink_F3O_of`, residuals by `ResOneCellStmt`) bounds `wCut(ord i)`; the outer
connectors by J6 pos; `wMass_F3`, `size_F3`, `grade_ge_F3` and the rows `log_8Kst_le`, `rho_row0`
close the constants. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPBXM QPBXT QPBXTC QUBxTree QUY1Tree QPBXTCWeight QPBXTCLink QPT2Cover
open QPBXTC.CEx (ceval)

namespace QPBXTCWeightCore

/-- `C_w ≤ 16`. -/
theorem cw_le_16 : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1 ≤ 16 := by
  have h := log_8Kst_le
  have : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) ≤ (1 / 8 + 1 / 40) * 100 := by
    gcongr
  linarith

/-- The old atom expression evaluates to the atom. -/
theorem ctex_atom (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (a : (St F γ ω L j).aIdx) :
    ceval (.tex ((texAt F γ ω L j).atom a)) = ((St F γ ω L j).atom a).op := by
  rw [ceval_eq_eval_forget]
  have h2 : ((texAt F γ ω L j).atom a).forget = (exAt F γ ω L j).atom a := by
    rw [← forget_texAt]; rfl
  show Ex.eval ((texAt F γ ω L j).atom a).forget = _
  rw [h2]
  exact eval_exAt_atom F γ ω L j a

/-- A product over the connector slots against the list product of weights and sum of grades. -/
theorem conn_prod {ι : Type*} {Γ : ℝ} (hΓ : 0 ≤ Γ) (f w : ι → ℝ) (g : ι → ℕ) :
    ∀ l : List ι, (∀ b ∈ l, 0 ≤ f b ∧ f b ≤ w b * Γ ^ g b) →
      (l.map f).prod ≤ (l.map w).prod * Γ ^ (l.map g).sum
  | [], _ => by simp
  | b :: l, h => by
      have hb := h b (List.mem_cons_self ..)
      have ih := conn_prod hΓ f w g l fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hf0 : 0 ≤ (l.map f).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact (h y (List.mem_cons_of_mem _ hy)).1
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      calc f b * (l.map f).prod ≤ (w b * Γ ^ g b) * ((l.map w).prod * Γ ^ (l.map g).sum) :=
            mul_le_mul hb.2 ih hf0 (hb.1.trans hb.2)
        _ = w b * (l.map w).prod * (Γ ^ g b * Γ ^ (l.map g).sum) := by ring

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **WEIGHT0 at `YRuleF3CO`, the work-order signature** (W6). -/
theorem weight0_F3O_of_core (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3 P q) γ) (hC : CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    (hN : WNEqStmt) (hR : ResOneCellStmt (QXFinal3.F3 P q) γ)
    (hCore : CoreStmt (QXFinal3.F3 P q) γ QPBXTCStruct.Kst (8 * QPBXTCStruct.Kst)) :
    WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) QPBXTCStruct.Kst
      ((1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1) QPBXY.ρwT := by
  set F := QXFinal3.F3 P q with hF
  intro L ω j
  set X := St F γ ω L j with hXdef
  intro i t hf τ hτ
  set cut := cutYO F γ (2 / 3) L ω j i t with hcut
  set n := grade F γ ω L j i with hn
  set α := (X.ord.entry i).weight with hαdef
  set ε := (F.P γ).ε with hεdef
  set Γ := (F.P γ).Γ with hΓdef
  set K := QPBXTCStruct.Kst with hK
  -- constants
  have hε := QXFinal.eps_X hγ
  have hc := ctxF3_good hγ (QPBXY.rootT F γ L ω j i) (rootCell X) (F.P γ).s (2 / 3)
  have hΓ0 : 0 < Γ := hc.Γ0
  have hK0 : 0 < K := Kst_pos
  have hJ := QUWt.leafMaj_F3 hγ hf.1 L j
  have hlx := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt hlx hf.1 L j
  have hα0 : 0 ≤ α := (hX.j0.ord i).2.2.le
  -- 1. WNEQ: the root monomial
  have hτ' : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.1 hτ).1
  rw [hN L K cut _ τ hτ']
  -- 2. the root split
  set Y := texCAt F γ ω L j
  set Tt := texAt F γ ω L j
  have hroot : wCut K cut (texShellAtC F γ ω L j i t) = 2 ^ t.conns.length * (|(1 : ℝ)| * K) *
      (2 * wCut K cut (Y.ord i)) *
      ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ := rfl
  rw [hroot, abs_one, one_mul]
  -- the connectors
  have hacc : t ∈ Weak.acc (F.Pr γ ω) X i := hf.2.2.2.2.1
  have hsh : t ∈ Weak.shells X i := (Finset.mem_filter.1 hacc).1
  have hpos : ∀ b ∈ t.conns, (X.atom b).IsPos := by
    intro b hb
    have h := PX.conns_mem hsh hb
    unfold Weak.conn PV.Frame.conn State.posSet at h
    exact (Finset.mem_filter.mp h).2.1
  have hconn : ∀ b ∈ t.conns, 0 ≤ ‖(X.atom b).op‖ ∧
      ‖(X.atom b).op‖ ≤ (X.atom b).weight * Γ ^ (X.atom b).grade := by
    intro b hb
    refine ⟨norm_nonneg _, ?_⟩
    obtain ⟨p, y, a, I0, hk⟩ := hpos b hb
    have h1 := hJ.2.2.1 b p y a I0 hk
    unfold Atom.weight Atom.grade
    rw [hk]
    exact h1
  have hprodC : ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ ≤
      (t.conns.map fun b => (X.atom b).weight).prod *
        Γ ^ (t.conns.map fun b => (X.atom b).grade).sum := by
    have e : ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ =
        (t.conns.map fun b => ‖(X.atom b).op‖).prod := by
      rw [← Fin.prod_univ_fun_getElem]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ctex_atom]; rfl
    rw [e]
    exact conn_prod hΓ0.le _ _ _ t.conns hconn
  have hA0 : 0 ≤ (t.conns.map fun b => (X.atom b).weight).prod := by
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, y, a, I0, hk⟩ := hpos b hb
    unfold Atom.weight; rw [hk]; exact (hX.j0.pos b p y a I0 hk).2.le
  -- 3. CORE at the root
  have hTL := treeLink_F3O_of γ hγ hS hC L ω j i t hf
  have hres : ∀ p ms cc iv, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some (.leaf .res ms cc iv) →
      QUY1Sharp.StopClass23 (QPBXY.rootT F γ L ω j i) (rootCell X) (F.P γ).s (2 / 3) p :=
    fun p ms cc iv h => Or.inl (hR L ω j i t hf p ms cc iv h)
  obtain ⟨Fs, hFs, hcore⟩ := (hCore L ω hf.1 hf.2.1 j cut (QPBXY.rootT F γ L ω j i)
    (QPBXY.StopAt F γ (2 / 3) L ω j i) (rootCell X) (F.P γ).s (2 / 3) (fun _ h => h) hres).1 i []
    rfl hTL
  set gs := ((runTrees F γ ω L j).ord i).gens with hgs
  set W := QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs with hW
  have hWn : (W : ℝ) ≤ 3 / 20 * n := QUTreeF3.wMass_F3 P q hγ hf hFs.2
  have hgn : (gs : ℝ) ≤ 1 / 8 * n := (QUWt.size_F3 hγ hf.1 L j i).1
  have hn40 : (40 : ℝ) ≤ n := QUWt.grade_ge_F3 hγ hf.1 L j i
  have hcore' : wCut K cut (Y.ord i) ≤ (8 * K) ^ gs * α * Γ ^ n *
      ε ^ ((n : ℝ) - W - (F.P γ).κ * n) := hcore
  have hw0 : 0 ≤ wCut K cut (Y.ord i) := wCut_nonneg hK0.le _ _
  -- 4. the majorant
  have hnc : ¬ Weak.Crowded (F.Pr γ ω) X i := hf.2.2.2.1
  have hreset : Weak.reset (F.Pr γ ω) X i = n := by
    unfold Weak.reset; simp only [hnc, ↓reduceIte]; rfl
  have hKsh : (1 : ℝ) ≤ (F.Pr γ ω).Ksh := QPConstEx.KshS_ge_one
  have htM : Weak.tM (F.Pr γ ω) X i t = (F.Pr γ ω).Ksh * α *
      (t.conns.map fun b => (X.atom b).weight).prod *
      (Γ ^ n * Γ ^ (t.conns.map fun b => (X.atom b).grade).sum) := by
    unfold Weak.tM Params.M Weak.tWeight Weak.tGrade
    rw [hreset, Nat.sub_self, pow_zero, mul_one, pow_add]
    rfl
  rw [htM]
  -- 5. constants
  set A := (t.conns.map fun b => (X.atom b).weight).prod
  set G := Γ ^ (t.conns.map fun b => (X.atom b).grade).sum
  have hG0 : 0 ≤ G := pow_nonneg hΓ0.le _
  have hnc2 : t.conns.length ≤ 2 := PX.ShellIx.conns_length t
  have h2c : (2 : ℝ) ^ t.conns.length ≤ 4 := by
    calc (2 : ℝ) ^ t.conns.length ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hnc2
      _ = 4 := by norm_num
  have hlog0 : 0 ≤ Real.log (8 * K) := Real.log_nonneg (by norm_num [hK, QPBXTCStruct.Kst])
  have hB : (8 * K) ^ (gs + 1) ≤
      Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n) := by
    have h8 : (0 : ℝ) < 8 * K := by positivity
    rw [← Real.exp_log (pow_pos h8 (gs + 1)), Real.log_pow, Real.exp_le_exp]
    push_cast
    have : ((gs : ℝ) + 1) ≤ (1 / 8 + 1 / 40) * n := by linarith only [hgn, hn40]
    have h1 := mul_le_mul_of_nonneg_right this hlog0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith only [h1, hn0]
  have hεe : ε ^ ((n : ℝ) - W - (F.P γ).κ * n) ≤ ε ^ ((n : ℝ) - QPBXY.ρwT * n) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2
    have hρ := mul_le_mul_of_nonneg_right rho_row0.1 (Nat.cast_nonneg n)
    have hκ : (F.P γ).κ = QPConstEx.κT := rfl
    rw [hκ]
    linarith only [hWn, hρ]
  have hεp : 0 ≤ ε ^ ((n : ℝ) - W - (F.P γ).κ * n) := Real.rpow_nonneg hε.1.le _
  have hexp0 : 0 ≤ Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n) := (Real.exp_pos _).le
  have hΓn : 0 ≤ Γ ^ n := pow_nonneg hΓ0.le _
  have hgs0 : 0 ≤ (8 * K) ^ gs := by positivity
  set Pc := ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ with hPc
  set w := wCut K cut (Y.ord i)
  set E1 := ε ^ ((n : ℝ) - W - (F.P γ).κ * n)
  set E2 := ε ^ ((n : ℝ) - QPBXY.ρwT * n)
  set Ex := Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n)
  set Ksh := (F.Pr γ ω).Ksh
  have hPc0 : 0 ≤ Pc := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hE2 : 0 ≤ E2 := Real.rpow_nonneg hε.1.le _
  have hR0 : 0 ≤ (8 * K) ^ gs * α * Γ ^ n * E1 := by positivity
  have s1 : 2 ^ t.conns.length * K * (2 * w) * Pc ≤ 4 * K * (2 * ((8 * K) ^ gs * α * Γ ^ n * E1)) *
      (A * G) := by
    have a1 : 2 ^ t.conns.length * K ≤ 4 * K := mul_le_mul_of_nonneg_right h2c hK0.le
    have a2 : 2 * w ≤ 2 * ((8 * K) ^ gs * α * Γ ^ n * E1) :=
      mul_le_mul_of_nonneg_left hcore' (by norm_num)
    have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
    exact mul_le_mul a3 hprodC hPc0 (by positivity)
  have s2 : (8 * K) ^ (gs + 1) * (α * A * (Γ ^ n * G)) * E1 ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := by
    have hm : 0 ≤ α * A * (Γ ^ n * G) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hB hm) hεe hεp (by positivity)
  have s3 : Ex * (α * A * (Γ ^ n * G)) * E2 ≤ Ksh * α * A * (Γ ^ n * G) * Ex * E2 := by
    have hm : 0 ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := by positivity
    exact (le_mul_of_one_le_left hm hKsh).trans_eq (by ring)
  calc 2 ^ t.conns.length * K * (2 * w) * Pc
      ≤ 4 * K * (2 * ((8 * K) ^ gs * α * Γ ^ n * E1)) * (A * G) := s1
    _ = (8 * K) ^ (gs + 1) * (α * A * (Γ ^ n * G)) * E1 := by ring
    _ ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := s2
    _ ≤ Ksh * α * A * (Γ ^ n * G) * Ex * E2 := s3

/-- **WEIGHT0 at `YRuleF3CO`** (W5 + W6): from `SpineStmt`, `CoincStmt (2/3)`, `WNEqStmt`,
`ResOneCellStmt` and `PrefixSharpStmt` (CORE discharged by `core_F3`). -/
theorem weight0_F3O (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3 P q) γ) (hC : CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    (hN : WNEqStmt) (hR : ResOneCellStmt (QXFinal3.F3 P q) γ)
    (hP : PrefixSharpStmt (QXFinal3.F3 P q) γ) :
    WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) QPBXTCStruct.Kst
      ((1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1) QPBXY.ρwT :=
  weight0_F3O_of_core γ hγ hS hC hN hR (core_F3 P q γ hγ hP)

end F3

end QPBXTCWeightCore

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCWeightCore
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem weight0_F3O_of_coreg (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3))
    (hN : WNEqStmt) (hR : ResOneCellStmt (QXFinal3.F3g Crec P q) γ)
    (hCore : CoreStmt (QXFinal3.F3g Crec P q) γ QPBXTCStruct.Kst (8 * QPBXTCStruct.Kst)) :
    WeightStmtC0 (YRuleF3COg Crec (P := P) (q := q) γ) QPBXTCStruct.Kst
      ((1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1) QPBXY.ρwT := by
  set F := (QXFinal3.F3g Crec) P q with hF
  intro L ω j
  set X := St F γ ω L j with hXdef
  intro i t hf τ hτ
  set cut := cutYO F γ (2 / 3) L ω j i t with hcut
  set n := grade F γ ω L j i with hn
  set α := (X.ord.entry i).weight with hαdef
  set ε := (F.P γ).ε with hεdef
  set Γ := (F.P γ).Γ with hΓdef
  set K := QPBXTCStruct.Kst with hK
  -- constants
  have hε := QXFinal.eps_X hγ
  have hc := ctxF3_goodg hγ (QPBXY.rootT F γ L ω j i) (rootCell X) (F.P γ).s (2 / 3)
  have hΓ0 : 0 < Γ := hc.Γ0
  have hK0 : 0 < K := Kst_pos
  have hJ := QUWt.leafMaj_F3g hγ hf.1 L j
  have hlx := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt hlx hf.1 L j
  have hα0 : 0 ≤ α := (hX.j0.ord i).2.2.le
  -- 1. WNEQ: the root monomial
  have hτ' : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.1 hτ).1
  rw [hN L K cut _ τ hτ']
  -- 2. the root split
  set Y := texCAt F γ ω L j
  set Tt := texAt F γ ω L j
  have hroot : wCut K cut (texShellAtC F γ ω L j i t) = 2 ^ t.conns.length * (|(1 : ℝ)| * K) *
      (2 * wCut K cut (Y.ord i)) *
      ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ := rfl
  rw [hroot, abs_one, one_mul]
  -- the connectors
  have hacc : t ∈ Weak.acc (F.Pr γ ω) X i := hf.2.2.2.2.1
  have hsh : t ∈ Weak.shells X i := (Finset.mem_filter.1 hacc).1
  have hpos : ∀ b ∈ t.conns, (X.atom b).IsPos := by
    intro b hb
    have h := PX.conns_mem hsh hb
    unfold Weak.conn PV.Frame.conn State.posSet at h
    exact (Finset.mem_filter.mp h).2.1
  have hconn : ∀ b ∈ t.conns, 0 ≤ ‖(X.atom b).op‖ ∧
      ‖(X.atom b).op‖ ≤ (X.atom b).weight * Γ ^ (X.atom b).grade := by
    intro b hb
    refine ⟨norm_nonneg _, ?_⟩
    obtain ⟨p, y, a, I0, hk⟩ := hpos b hb
    have h1 := hJ.2.2.1 b p y a I0 hk
    unfold Atom.weight Atom.grade
    rw [hk]
    exact h1
  have hprodC : ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ ≤
      (t.conns.map fun b => (X.atom b).weight).prod *
        Γ ^ (t.conns.map fun b => (X.atom b).grade).sum := by
    have e : ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ =
        (t.conns.map fun b => ‖(X.atom b).op‖).prod := by
      rw [← Fin.prod_univ_fun_getElem]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ctex_atom]; rfl
    rw [e]
    exact conn_prod hΓ0.le _ _ _ t.conns hconn
  have hA0 : 0 ≤ (t.conns.map fun b => (X.atom b).weight).prod := by
    refine List.prod_nonneg fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, y, a, I0, hk⟩ := hpos b hb
    unfold Atom.weight; rw [hk]; exact (hX.j0.pos b p y a I0 hk).2.le
  -- 3. CORE at the root
  have hTL := treeLink_F3O_ofg γ hγ hS hC L ω j i t hf
  have hres : ∀ p ms cc iv, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some (.leaf .res ms cc iv) →
      QUY1Sharp.StopClass23 (QPBXY.rootT F γ L ω j i) (rootCell X) (F.P γ).s (2 / 3) p :=
    fun p ms cc iv h => Or.inl (hR L ω j i t hf p ms cc iv h)
  obtain ⟨Fs, hFs, hcore⟩ := (hCore L ω hf.1 hf.2.1 j cut (QPBXY.rootT F γ L ω j i)
    (QPBXY.StopAt F γ (2 / 3) L ω j i) (rootCell X) (F.P γ).s (2 / 3) (fun _ h => h) hres).1 i []
    rfl hTL
  set gs := ((runTrees F γ ω L j).ord i).gens with hgs
  set W := QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs with hW
  have hWn : (W : ℝ) ≤ 3 / 20 * n := QUTreeF3.wMass_F3g P q hγ hf hFs.2
  have hgn : (gs : ℝ) ≤ 1 / 8 * n := (QUWt.size_F3g hγ hf.1 L j i).1
  have hn40 : (40 : ℝ) ≤ n := QUWt.grade_ge_F3g hγ hf.1 L j i
  have hcore' : wCut K cut (Y.ord i) ≤ (8 * K) ^ gs * α * Γ ^ n *
      ε ^ ((n : ℝ) - W - (F.P γ).κ * n) := hcore
  have hw0 : 0 ≤ wCut K cut (Y.ord i) := wCut_nonneg hK0.le _ _
  -- 4. the majorant
  have hnc : ¬ Weak.Crowded (F.Pr γ ω) X i := hf.2.2.2.1
  have hreset : Weak.reset (F.Pr γ ω) X i = n := by
    unfold Weak.reset; simp only [hnc, ↓reduceIte]; rfl
  have hKsh : (1 : ℝ) ≤ (F.Pr γ ω).Ksh := QPConstEx.KshS_ge_one
  have htM : Weak.tM (F.Pr γ ω) X i t = (F.Pr γ ω).Ksh * α *
      (t.conns.map fun b => (X.atom b).weight).prod *
      (Γ ^ n * Γ ^ (t.conns.map fun b => (X.atom b).grade).sum) := by
    unfold Weak.tM Params.M Weak.tWeight Weak.tGrade
    rw [hreset, Nat.sub_self, pow_zero, mul_one, pow_add]
    rfl
  rw [htM]
  -- 5. constants
  set A := (t.conns.map fun b => (X.atom b).weight).prod
  set G := Γ ^ (t.conns.map fun b => (X.atom b).grade).sum
  have hG0 : 0 ≤ G := pow_nonneg hΓ0.le _
  have hnc2 : t.conns.length ≤ 2 := PX.ShellIx.conns_length t
  have h2c : (2 : ℝ) ^ t.conns.length ≤ 4 := by
    calc (2 : ℝ) ^ t.conns.length ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hnc2
      _ = 4 := by norm_num
  have hlog0 : 0 ≤ Real.log (8 * K) := Real.log_nonneg (by norm_num [hK, QPBXTCStruct.Kst])
  have hB : (8 * K) ^ (gs + 1) ≤
      Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n) := by
    have h8 : (0 : ℝ) < 8 * K := by positivity
    rw [← Real.exp_log (pow_pos h8 (gs + 1)), Real.log_pow, Real.exp_le_exp]
    push_cast
    have : ((gs : ℝ) + 1) ≤ (1 / 8 + 1 / 40) * n := by linarith only [hgn, hn40]
    have h1 := mul_le_mul_of_nonneg_right this hlog0
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith only [h1, hn0]
  have hεe : ε ^ ((n : ℝ) - W - (F.P γ).κ * n) ≤ ε ^ ((n : ℝ) - QPBXY.ρwT * n) := by
    apply Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2
    have hρ := mul_le_mul_of_nonneg_right rho_row0.1 (Nat.cast_nonneg n)
    have hκ : (F.P γ).κ = QPConstEx.κT := rfl
    rw [hκ]
    linarith only [hWn, hρ]
  have hεp : 0 ≤ ε ^ ((n : ℝ) - W - (F.P γ).κ * n) := Real.rpow_nonneg hε.1.le _
  have hexp0 : 0 ≤ Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n) := (Real.exp_pos _).le
  have hΓn : 0 ≤ Γ ^ n := pow_nonneg hΓ0.le _
  have hgs0 : 0 ≤ (8 * K) ^ gs := by positivity
  set Pc := ∏ k : Fin t.conns.length, ‖ceval (.tex (Tt.atom (t.conns.get k)))‖ with hPc
  set w := wCut K cut (Y.ord i)
  set E1 := ε ^ ((n : ℝ) - W - (F.P γ).κ * n)
  set E2 := ε ^ ((n : ℝ) - QPBXY.ρwT * n)
  set Ex := Real.exp (((1 / 8 + 1 / 40) * Real.log (8 * K) + 1) * n)
  set Ksh := (F.Pr γ ω).Ksh
  have hPc0 : 0 ≤ Pc := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hE2 : 0 ≤ E2 := Real.rpow_nonneg hε.1.le _
  have hR0 : 0 ≤ (8 * K) ^ gs * α * Γ ^ n * E1 := by positivity
  have s1 : 2 ^ t.conns.length * K * (2 * w) * Pc ≤ 4 * K * (2 * ((8 * K) ^ gs * α * Γ ^ n * E1)) *
      (A * G) := by
    have a1 : 2 ^ t.conns.length * K ≤ 4 * K := mul_le_mul_of_nonneg_right h2c hK0.le
    have a2 : 2 * w ≤ 2 * ((8 * K) ^ gs * α * Γ ^ n * E1) :=
      mul_le_mul_of_nonneg_left hcore' (by norm_num)
    have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
    exact mul_le_mul a3 hprodC hPc0 (by positivity)
  have s2 : (8 * K) ^ (gs + 1) * (α * A * (Γ ^ n * G)) * E1 ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := by
    have hm : 0 ≤ α * A * (Γ ^ n * G) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hB hm) hεe hεp (by positivity)
  have s3 : Ex * (α * A * (Γ ^ n * G)) * E2 ≤ Ksh * α * A * (Γ ^ n * G) * Ex * E2 := by
    have hm : 0 ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := by positivity
    exact (le_mul_of_one_le_left hm hKsh).trans_eq (by ring)
  calc 2 ^ t.conns.length * K * (2 * w) * Pc
      ≤ 4 * K * (2 * ((8 * K) ^ gs * α * Γ ^ n * E1)) * (A * G) := s1
    _ = (8 * K) ^ (gs + 1) * (α * A * (Γ ^ n * G)) * E1 := by ring
    _ ≤ Ex * (α * A * (Γ ^ n * G)) * E2 := s2
    _ ≤ Ksh * α * A * (Γ ^ n * G) * Ex * E2 := s3

theorem weight0_F3Og (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3))
    (hN : WNEqStmt) (hR : ResOneCellStmt (QXFinal3.F3g Crec P q) γ)
    (hP : PrefixSharpStmt (QXFinal3.F3g Crec P q) γ) :
    WeightStmtC0 (YRuleF3COg Crec (P := P) (q := q) γ) QPBXTCStruct.Kst
      ((1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1) QPBXY.ρwT :=
  weight0_F3O_of_coreg γ hγ hS hC hN hR (core_F3g P q γ hγ hP)

end QPBXTCWeightCore

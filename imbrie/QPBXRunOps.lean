import imbrie.QPBXRunChain
import imbrie.QPBXTCLinkF3
import imbrie.QPBXRunCount
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # QPBXRunOps · OPS-RUN at `2000` over the connector-exposing expansion (package C10)

Round QA (2026-12-08), package **C10 OPS-RUN**; log `QP_RUN_log.md`.

**Theorem (`opsRun_F3O`).** For every `γ` in range, every `q`: from TREE-LINK's two open inputs
`QPBXTCLink.SpineStmt` and `QPBXTCLink.CoincStmt (2/3)`,
`QPBXTC.OpsRunStmtC (QPBXTCLink.YRuleF3CO γ) 2000`, with the constant `≈ 150` on paper
(`4 + opsB ≤ 91 + 72 (j+1) + 76 n ≤ 150.3 n`). The general form **`opsRun_of_TL`** needs only `TL`
at the rule's own cut (any stop class), at every capped shell of `F3`.

**Route** (no bounded depth anywhere: exposed shells may nest through every stage).
* `ops_TL` (induction on `TL`, `TLG`, `TLC`): the operation count of the exposed region of `e`
  placed at `p` is at most `36 b + psi b s (sub t p)`, when the wrapper chains of `e` are controlled
  at the clock `b` (`QPBXRun.CC`). Every structural node of the exposed region sits at a node of the
  actual tree (TL); a cut note is opaque (`0`); a crowded principal's note is cut (TL's `crowd`); a
  creation note's key is the key of its word (TL's `note`), so the word's clock bounds the wrapper
  chains of its seed, colleagues' principals and connectors (`CC`).
* `ccs_run` (`QPBXRunChain`): along the run, chains have at most `3c` wrappers, `c` the clock of the
  word that consumes them (one `note` per pass, `note` and `conj` per step since creation).
* `psi_le` (`QPBXRunCount`): `psi ≤ 12 + 36 c + (12 + Wt) n` with `Wt ≤ 64` at `F3` (the clock
  weight `Σ_ℓ (135 + 288 ℓ)/a′_ℓ`: per word of clock `ℓ` at most `n/a′_ℓ`-many colleagues, words
  nested by chronology).
* The root: `rootC` adds `24 + rows + 12` and `16` per (opaque) outer connector; its own chain has
  `≤ 3(j+1)` wrappers, and `j + 1 ≤ a_{j+1} ≤ n`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT QPBXTC QUBxTree QUY1Tree

namespace QPBXRun

variable {L : ℕ}

/-! ## 1. The exposed region against the tree -/

/-- A bare word in `TL` sits at a word of the tree. -/
theorem TL_word_sub {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} {p : List ℕ} {e : CEx L}
    (h : TL t cut Cls p e) (hw : isWord e = true) :
    ∃ c' sk iv x ys gs, sub t p = some (.word c' sk iv x ys gs) := by
  cases e with
  | word c s n sh =>
    cases h with
    | word hs _ _ => exact ⟨_, _, _, _, _, _, hs⟩
  | _ => simp [isWord] at hw

/-- `psi` at a word does not depend on the clock and the split flag above. -/
theorem psi_word (b b' : ℕ) (s s' : Bool) (c' : ℕ) (sk : SK) (iv : Finset ℕ) (x : ℕ) (ys gs : AT) :
    psi b s (.word c' sk iv x ys gs) = psi b' s' (.word c' sk iv x ys gs) := rfl

theorem sum_ofFn_add {m : ℕ} (g : CEx L → ℕ) (sh : Fin m → CEx L) :
    ((List.ofFn sh).map fun e => 16 + g e).sum = ∑ k, (16 + g (sh k)) :=
  QPBXTCSel.sum_ofFn_map (fun e => 16 + g e) sh

theorem cc_ofFn {m b : ℕ} {sh : Fin m → CEx L} (h : ∀ k, CC b 0 true false (sh k)) :
    ∀ e ∈ List.ofFn sh, CC b 0 true false e := by
  intro e he
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
  exact h k

mutual
/-- **The OPS cost of an exposed region against the tree** (`w = true`: a bare word directly below
its creation note, whose clock is the tree word's clock `b`). -/
theorem ops_TL {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {e : CEx L}, TL t cut Cls p e → ∀ {y : AT}, sub t p = some y →
      ∀ {b a : ℕ} {s w : Bool}, CC b a s w e → (w = true → ∃ r, QPBXY.atKey y = some (b, r)) →
        opsE cut e + 12 * a ≤ (if w = true then 12 * a else 36 * b) + psi b s y
  | _, _, .noteCut hc _, _, _, _, _, _, _, hcc, _ => by
      obtain ⟨hw, ha, -⟩ := hcc
      subst hw
      simp only [opsE, hc, ite_true, Bool.false_eq_true, ite_false]
      omega
  | _, .note m e, .note hc h hkey, y, hy, b, a, s, w, hcc, _ => by
      obtain ⟨hw, ha, hW, hN⟩ := hcc
      subst hw
      simp only [opsE, hc, Bool.false_eq_true, ite_false]
      cases hwe : isWord e with
      | true =>
        obtain ⟨y', hy', hk⟩ := hkey (isWordC_of_isWord hwe)
        rw [hy] at hy'
        cases hy'
        have h1 := ops_TL h hy (hW hwe) (fun _ => ⟨_, hk⟩)
        obtain ⟨c', sk, iv, x, ys, gs, hs⟩ := TL_word_sub h hwe
        rw [hy] at hs
        cases hs
        rw [psi_word m.k b s s] at h1
        simp only [ite_true, mul_zero, add_zero] at h1
        omega
      | false =>
        have h1 := ops_TL h hy (hN hwe) (fun h => by cases h)
        simp only [Bool.false_eq_true, ite_false] at h1
        omega
  | _, _, .conj h, y, hy, b, a, s, w, hcc, _ => by
      obtain ⟨hw, ha, hc⟩ := hcc
      subst hw
      have h1 := ops_TL h hy hc (fun h => by cases h)
      simp only [opsE, Bool.false_eq_true, ite_false] at h1 ⊢
      omega
  | _, _, .start _, _, _, b, a, _, w, hcc, _ => by
      obtain ⟨hw, ha⟩ := hcc
      subst hw
      simp only [opsE, Bool.false_eq_true, ite_false]
      omega
  | _, _, .table _, _, _, b, a, _, w, hcc, _ => by
      obtain ⟨hw, ha⟩ := hcc
      subst hw
      simp only [opsE, Bool.false_eq_true, ite_false]
      omega
  | _, _, .res _, _, _, b, a, _, w, hcc, _ => by
      obtain ⟨hw, ha⟩ := hcc
      subst hw
      simp only [opsE, Bool.false_eq_true, ite_false]
      omega
  | _, _, .pinch hs h, y, hy, b, a, s, w, hcc, _ => by
      obtain ⟨hw, hst, ha, hc⟩ := hcc
      subst hw hst
      rw [hs] at hy
      cases hy
      have h1 := ops_TL h (QPBXTCSel.sub_child hs 0) hc (fun h => by cases h)
      simp only [opsE, psi, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
      omega
  | _, _, .offd hs h, y, hy, b, a, s, w, hcc, _ => by
      obtain ⟨hw, hst, ha, hc⟩ := hcc
      subst hw hst
      rw [hs] at hy
      cases hy
      have h1 := ops_TL h (QPBXTCSel.sub_child hs 0) hc (fun h => by cases h)
      simp only [opsE, psi, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
      omega
  | _, _, .crowd hs hc, y, hy, b, a, s, w, hcc, _ => by
      obtain ⟨hw, hst, ha, -⟩ := hcc
      subst hw
      rw [hs] at hy
      cases hy
      simp only [opsE, psi, hc, ite_true, Bool.false_eq_true, ite_false]
      omega
  | _, .word c sd n sh, .word hs hseed hcols, y, hy, b, a, s, w, hcc, hkw => by
      obtain ⟨hw, hcs, hcsh⟩ := hcc
      subst hw
      rw [hs] at hy
      cases hy
      obtain ⟨r, hr⟩ := hkw rfl
      simp only [QPBXY.atKey, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have h1 := ops_TL hseed (QPBXTCSel.sub_child hs 0) hcs (fun h => by cases h)
      have h2 := ops_TLG hcols (QPBXTCSel.sub_child hs 1) (cc_ofFn hcsh)
      rw [sum_ofFn_add] at h2
      simp only [opsE, psi, Bool.false_eq_true, ite_false, ite_true] at h1 h2 ⊢
      omega
/-- The colleague list of a word. -/
theorem ops_TLG {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {l : List (CEx L)}, TLG t cut Cls p l → ∀ {y : AT}, sub t p = some y →
      ∀ {b : ℕ}, (∀ e ∈ l, CC b 0 true false e) →
        (l.map fun e => 16 + opsE cut e).sum ≤ psi b true y
  | _, _, .nil hs, y, hy, b, _ => by simp
  | _, _, .cons (σ := σ) (cs := cs) hs hprin hconns hrest, y, hy, b, hcc => by
      rw [hs] at hy
      cases hy
      obtain ⟨-, -, hw3, hp, hcs⟩ := hcc _ (List.mem_cons.2 (Or.inl rfl))
      have h1 := ops_TL hprin (QPBXTCSel.sub_child hs 0) hp (fun h => by cases h)
      have h2 := ops_TLC hconns (QPBXTCSel.sub_child hs 1) (cc_ofFn hcs)
      have h3 := ops_TLG hrest (QPBXTCSel.sub_child hs 2)
        (fun e he => hcc e (List.mem_cons_of_mem _ he))
      rw [sum_ofFn_add] at h2
      simp only [List.map_cons, List.sum_cons, opsE, psi, Bool.false_eq_true, ite_false] at h1 h2 h3 ⊢
      omega
/-- The connector list of a colleague. -/
theorem ops_TLC {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop} :
    ∀ {p : List ℕ} {l : List (CEx L)}, TLC t cut Cls p l → ∀ {y : AT}, sub t p = some y →
      ∀ {b : ℕ}, (∀ e ∈ l, CC b 0 true false e) →
        (l.map fun e => 16 + opsE cut e).sum ≤ psi b true y
  | _, _, .nil hs, y, hy, b, _ => by simp
  | _, _, .cons hs h hrest, y, hy, b, hcc => by
      rw [hs] at hy
      cases hy
      have h1 := ops_TL h (QPBXTCSel.sub_child hs 0) (hcc _ (by simp)) (fun h => by cases h)
      have h2 := ops_TLC hrest (QPBXTCSel.sub_child hs 1)
        (fun e he => hcc e (List.mem_cons_of_mem _ he))
      simp only [List.map_cons, List.sum_cons, psi, Bool.false_eq_true, ite_false] at h1 h2 ⊢
      omega
end

/-! ## 2. OPS-RUN at `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **`j + 1 ≤ n`** for every ordinary record of the state after `j` steps (J4: `n ≥ a_{j+1}`,
`a_k ≥ 22 + 15 k`). -/
theorem clock_le_grade {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : ((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.idx) :
    j + 1 ≤ (((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
  have h4 := hX.j4.ord i
  rw [hk] at h4
  have h1 : 22 + 15 * (j + 1) ≤ ((QXFinal3.F3 P q).Pr γ ω).a (j + 1) := QPConstEx.aT_ge_lin (j + 1)
  exact le_trans (by omega : j + 1 ≤ 22 + 15 * (j + 1)) (le_trans h1 h4)

/-- The clock of the state after `j` steps of the canonical run is `j + 1`. -/
theorem clock_runAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (St F γ ω L j).k = j + 1 := by
  have h := runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j
  have h0 : (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.k = 1 := rfl
  rw [h0, Nat.add_comm] at h
  exact h

/-- **Chain control of the canonical run**: every record after `j` steps is controlled at clock
`j + 1`. -/
theorem ccs_canon (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    CCS (j + 1) 2 (texCAt F γ ω L j) := by
  have h := ccs_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (le_of_eq rfl) j
  have hk := clock_runAt F γ ω L j
  rw [← hk]
  exact h

/-- **OPS-RUN at every constant `Ko ≥ 151` for every rule of `F3` whose cut satisfies TREE-LINK**
(any stop class), at every capped shell: `4 + opsB ≤ 91 + 72 (j + 1) + 76 n ≤ 150.3 n`. -/
theorem opsRun_of_TL_K {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) (Cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ),
      (St (QXFinal3.F3 P q) γ ω L j).ord.idx → List ℕ → Prop)
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t) (Cls L ω j i) []
          ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {Ko : ℝ} (hKo : 151 ≤ Ko) :
    OpsRunStmtC Y Ko := by
  intro L ω j i t hf τ hτ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKo (Nat.cast_nonneg _))
  have hω : AJGood.UnitBox ω := hf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  rw [opsB_toL_labelingsC _ _ τ hτ']
  -- the root shell
  have hroot : opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) ≤
      75 + opsE (Y.cut L ω j i t) ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i) := by
    have hw : (QPBXT.sinfo ((QXFinal3.F3 P q).Pr γ ω) j ((QXFinal3.F3 P q).runAt γ ω L j).1 i
        t).wins.length ≤ 3 := by
      simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t
    have hc := ShellIx.conns_length t
    simp only [texShellAtC, rootC, opsE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  -- the principal's exposed region
  have hcc : CC (j + 1) 0 true false ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i) :=
    CC.mono _ ((ccs_canon (QXFinal3.F3 P q) γ ω L j).ord i) le_rfl (by omega) (fun _ => rfl)
  have h1 := ops_TL (hTL L ω j i t hf) (y := QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) rfl hcc
    (fun h => by cases h)
  simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero] at h1
  -- the tree
  have hG := QUBxTreeRun.good_runTrees (QXFinal.legal_X _ hγ) hω L j
  have hg : ∀ ℓ, 1 ≤ ((QXFinal3.F3 P q).Pr γ ω).ashell ℓ := fun ℓ =>
    (SH.withRq_valid (QXFinal3.F3 P q).bp (QXFinal.legal_X _ hγ).valid).one_le_ashell ℓ
  have h2 := ((psi_le hg (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)).1 (j + 1) (j + 1)
    (hG.cord i) (hG.ford i _) (hG.sord i)).1
  have hm : (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i).mass = grade (QXFinal3.F3 P q) γ ω L j i :=
    hG.mord i
  rw [hm] at h2
  have hW := Wt_F3_le P q γ ω (j + 1)
  have hjn : j + 1 ≤ grade (QXFinal3.F3 P q) γ ω L j i := clock_le_grade hγ hω L j i
  have hn40 : (40 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := QUWt.grade_ge_F3 hγ hω L j i
  have hjn' : ((j + 1 : ℕ) : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by exact_mod_cast hjn
  have htot : 4 + opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) ≤
      79 + 36 * (j + 1) + psi (j + 1) true (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) := by
    omega
  have htot' : ((4 + opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) : ℕ) : ℝ) ≤
      79 + 36 * ((j + 1 : ℕ) : ℝ) + (psi (j + 1) true (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) : ℝ) := by
    exact_mod_cast htot
  have hnn : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  push_cast at h2 htot' hjn' ⊢
  nlinarith

/-- **OPS-RUN at `2000`** for every rule of `F3` whose cut satisfies TREE-LINK. -/
theorem opsRun_of_TL {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) (Cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ),
      (St (QXFinal3.F3 P q) γ ω L j).ord.idx → List ℕ → Prop)
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t) (Cls L ω j i) []
          ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i)) :
    OpsRunStmtC Y 2000 :=
  opsRun_of_TL_K hγ Y Cls hTL (by norm_num)

/-- **OPS-RUN at `YRuleF3CO`, every `Ko ≥ 151`**, from TREE-LINK's two open inputs. -/
theorem opsRun_F3O_K (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) {Ko : ℝ} (hKo : 151 ≤ Ko) :
    OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Ko :=
  opsRun_of_TL_K hγ (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) _
    (QPBXTCLink.treeLink_F3O_of γ hγ hS hC) hKo

/-- **OPS-RUN at `YRuleF3CO`, `2000`**, from TREE-LINK's two open inputs. -/
theorem opsRun_F3O (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) :
    OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 2000 :=
  opsRun_F3O_K γ hγ hS hC (by norm_num)

end F3

end QPBXRun

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem QPBXRun.clock_le_gradeg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : ((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.idx) :
    j + 1 ≤ (((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
  have h4 := hX.j4.ord i
  rw [hk] at h4
  have h1 : 22 + 15 * (j + 1) ≤ ((QXFinal3.F3g Crec P q).Pr γ ω).a (j + 1) := QPConstEx.aT_ge_lin (j + 1)
  exact le_trans (by omega : j + 1 ≤ 22 + 15 * (j + 1)) (le_trans h1 h4)

theorem QPBXRun.opsRun_of_TL_Kg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3g Crec P q) γ) (Cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ),
      (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx → List ℕ → Prop)
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (Y.cut L ω j i t) (Cls L ω j i) []
          ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    {Ko : ℝ} (hKo : 151 ≤ Ko) :
    OpsRunStmtC Y Ko := by
  intro L ω j i t hf τ hτ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKo (Nat.cast_nonneg _))
  have hω : AJGood.UnitBox ω := hf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  rw [opsB_toL_labelingsC _ _ τ hτ']
  -- the root shell
  have hroot : opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) ≤
      75 + opsE (Y.cut L ω j i t) ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i) := by
    have hw : (QPBXT.sinfo ((QXFinal3.F3g Crec P q).Pr γ ω) j ((QXFinal3.F3g Crec P q).runAt γ ω L j).1 i
        t).wins.length ≤ 3 := by
      simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t
    have hc := ShellIx.conns_length t
    simp only [texShellAtC, rootC, opsE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  -- the principal's exposed region
  have hcc : CC (j + 1) 0 true false ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i) :=
    CC.mono _ ((ccs_canon (QXFinal3.F3g Crec P q) γ ω L j).ord i) le_rfl (by omega) (fun _ => rfl)
  have h1 := ops_TL (hTL L ω j i t hf) (y := QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) rfl hcc
    (fun h => by cases h)
  simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero] at h1
  -- the tree
  have hG := QUBxTreeRun.good_runTrees (QXFinal.legal_X _ hγ) hω L j
  have hg : ∀ ℓ, 1 ≤ ((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ := fun ℓ =>
    (SH.withRq_valid (QXFinal3.F3g Crec P q).bp (QXFinal.legal_X _ hγ).valid).one_le_ashell ℓ
  have h2 := ((psi_le hg (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i)).1 (j + 1) (j + 1)
    (hG.cord i) (hG.ford i _) (hG.sord i)).1
  have hm : (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i).mass = grade (QXFinal3.F3g Crec P q) γ ω L j i :=
    hG.mord i
  rw [hm] at h2
  have hW := (Wt_F3_leg (Crec := Crec)) P q γ ω (j + 1)
  have hjn : j + 1 ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := clock_le_gradeg hγ hω L j i
  have hn40 : (40 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := QUWt.grade_ge_F3g hγ hω L j i
  have hjn' : ((j + 1 : ℕ) : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by exact_mod_cast hjn
  have htot : 4 + opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) ≤
      79 + 36 * (j + 1) + psi (j + 1) true (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) := by
    omega
  have htot' : ((4 + opsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) : ℕ) : ℝ) ≤
      79 + 36 * ((j + 1 : ℕ) : ℝ) + (psi (j + 1) true (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) : ℝ) := by
    exact_mod_cast htot
  have hnn : (0 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := Nat.cast_nonneg _
  push_cast at h2 htot' hjn' ⊢
  nlinarith

theorem QPBXRun.opsRun_F3O_Kg (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3g Crec P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3)) {Ko : ℝ} (hKo : 151 ≤ Ko) :
    OpsRunStmtC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) Ko :=
  opsRun_of_TL_Kg hγ (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) _
    (QPBXTCLink.treeLink_F3O_ofg γ hγ hS hC) hKo

end

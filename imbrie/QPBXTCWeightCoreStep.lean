import imbrie.QPBXTCWeightCoreDefs
import imbrie.QPBXMEx
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsCAsm
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QPBXTCWeightDefs
import imbrie.QPBXTCLinkRun

/-! # QPBXTCWeightCoreStep · CORE through one weak pass and one gated step (generic)

Round QA (2026-12-08), package **W5** of `BX_workorder6_weight.md`; log `QP_WEIGHTCORE_log.md`.

For any state `Y` with trees `T` and connector-exposing expressions `e`, the invariant `Inv` (the
three clauses of `QPBXTCWeight.CoreStmt` at one state, for one tree `c.t`, cut and stop class) is
carried through the weak pass `gpassZ` and any gated step `g` (`inv_step`), from facts about `Y`
alone (`PassFacts`: soundness, the residual norm `‖R_g‖ ≤ M(R_weight, p)`, the crowd reserve, the cap
`|cap| ≤ 1`, nonnegative weights, `K_sh ≥ 1`) and about the output (`OutFacts`: J6 and masses =
grades, used only at cut notes). Constructor by constructor (work order §3, "CORE route"):

* notes: cut ⇒ a stop of mass `p` (`ok_note`); uncut ⇒ the child;
* `conj T`: `‖T‖ ‖T*‖ ≤ 1`;
* words (PX words, `R`-words, `q`-words, (ZN) words): `|coef| 2^m ≤ 2^m/m!` (`coef_le`), seed by kind
  (`seed_ok`, `res_ok`), colleagues (`shells_ok`);
* colleagues: `2^n |cap| K · 2 ≤ 8K ≤ B K_sh`, principal uncut (IH) or crowded (the reserve,
  `prin_ok`), connectors: IH on positive atoms (`conns_ok`);
* tables never occur: the new tables of a step are not positive atoms, and connectors are positive. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXT QPBXTC QUBxTree QUY1Tree
  QPBXTCWeight QPBXTCLink

namespace QPBXTCWeightCore

open CEx

variable {L : ℕ}

theorem wCut_nonneg {K : ℝ} (hK : 0 ≤ K) (cut : Note L → Bool) (e : CEx L) : 0 ≤ wCut K cut e := by
  induction e with
  | tex e => exact norm_nonneg _
  | leaf k X => exact norm_nonneg _
  | pinch e ih => simpa only [wCut] using ih
  | offd e ih => simp only [wCut]; linarith
  | res lg e n sh D => exact norm_nonneg _
  | conj T e ih =>
      simp only [wCut]; exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ih
  | word cc s m sh ihs ihsh =>
      simp only [wCut]
      have := Finset.prod_nonneg fun k (_ : k ∈ Finset.univ) => ihsh k
      have := abs_nonneg cc
      positivity
  | shell σ cc κ0 p n nums cs ihp ihcs =>
      simp only [wCut]
      have := Finset.prod_nonneg fun k (_ : k ∈ Finset.univ) => ihcs k
      have := abs_nonneg cc
      positivity
  | note m e ih =>
      simp only [wCut]
      split_ifs
      · exact norm_nonneg _
      · exact ih

theorem ceval_note (m : Note L) (X : CEx L) : ceval (.note m X) = ceval X := rfl

theorem ceval_conj (T : Op L) (X : CEx L) : ceval (.conj T X) = T * ceval X * star T := rfl

/-! ## The setting -/

/-- The hypotheses of CORE on the tree and the constants. -/
structure Hyp (c : Ctx) (K : ℝ) (Cls : List ℕ → Prop) : Prop where
  good : c.Good
  K0 : 0 ≤ K
  B : c.B = 8 * K
  cls : ∀ p, Cls p → QUY1Sharp.StopClass23 c.t c.ρ c.s c.θ p
  res : ∀ p ms cc iv, sub c.t p = some (.leaf .res ms cc iv) →
    QUY1Sharp.StopClass23 c.t c.ρ c.s c.θ p

section Gen
variable (c : Ctx) (K : ℝ) (cut : Note L → Bool) (Cls : List ℕ → Prop)

/-- **The invariant**: the three clauses of `CoreStmt` at one state. -/
structure Inv {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i q, sub c.t q = some (T.ord i) → TL c.t cut Cls q (e.ord i) →
    OK c q (wCut K cut (e.ord i)) (T.ord i).gens (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade
  pend : ∀ x q, sub c.t q = some (T.pend x) → TL c.t cut Cls q (e.pend x) →
    OK c q (wCut K cut (e.pend x)) (T.pend x).gens (Y.st.pend.entry x).weight
      (Y.st.pend.entry x).grade
  atom : ∀ a q, (Y.st.atom a).IsPos → sub c.t q = some (T.atom a) → TL c.t cut Cls q (e.atom a) →
    OK c q (wCut K cut (e.atom a)) (T.atom a).gens (Y.st.atom a).weight (Y.st.atom a).grade

variable {c K cut Cls}

/-- **A note**: cut at a stop (`Fs = {q}`, mass = grade), or transparent. -/
theorem ok_note (H : Hyp c K Cls) {q : List ℕ} {y : AT} {m : Note L} {X : CEx L} {g : ℕ} {α : ℝ}
    {p : ℕ} (hq : sub c.t q = some y) (hm : y.mass = p) (hJ : ‖ceval X‖ ≤ α * c.Γ ^ p)
    (hU : TL c.t cut Cls q X → OK c q (wCut K cut X) g α p)
    (h : TL c.t cut Cls q (.note m X)) : OK c q (wCut K cut (.note m X)) g α p := by
  cases h with
  | noteCut hcut hcls =>
      have e : wCut K cut (.note m X) = ‖ceval X‖ := by
        simp only [wCut, hcut, ↓reduceIte]; rfl
      rw [e]
      exact ok_stop H.good hq (H.cls q hcls) g hm (norm_nonneg _) hJ
  | note hcut hX _ =>
      have e : wCut K cut (.note m X) = wCut K cut X := by
        simp only [wCut, hcut, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      exact hU hX

/-- **A conjugation by a contraction** costs nothing. -/
theorem ok_conj (H : Hyp c K Cls) {q : List ℕ} {T : Op L} {X : CEx L} {g : ℕ} {α : ℝ} {p : ℕ}
    (hT : ‖T‖ ≤ 1) (hT' : ‖star T‖ ≤ 1)
    (hU : TL c.t cut Cls q X → OK c q (wCut K cut X) g α p)
    (h : TL c.t cut Cls q (.conj T X)) : OK c q (wCut K cut (.conj T X)) g α p := by
  cases h with
  | conj hX =>
      refine (hU hX).mono ?_
      show ‖T‖ * ‖star T‖ * wCut K cut X ≤ wCut K cut X
      have h0 := wCut_nonneg H.K0 cut X
      have h1 : ‖T‖ * ‖star T‖ ≤ 1 := by
        calc ‖T‖ * ‖star T‖ ≤ 1 * 1 := mul_le_mul hT hT' (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [mul_nonneg (norm_nonneg T) (norm_nonneg (star T))]

theorem OKr.alpha_nonneg (hc : c.Good) {R : List ℕ → Prop} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ}
    (h : OKr c R v g α p) (hv : 0 ≤ v) : 0 ≤ α := by
  obtain ⟨Fs, -, -, hb⟩ := h
  exact QPBXTCWeightCore.alpha_nonneg hc hv hb

/-- The empty product. -/
theorem ok_one (H : Hyp c K Cls) (q : List ℕ) : OK c q 1 0 1 0 :=
  ok_strong H.good q 0 zero_le_one (by simp)

/-- **A word node**: `|coef| 2^m ≤ 2^m/m!`, seed at child `0`, colleagues at child `1`. -/
theorem word_ok (H : Hyp c K Cls) {q : List ℕ} {cc : ℕ} {sk : SK} {iv : Finset ℕ} {x : ℕ}
    {ys gs : AT} {coef : ℝ} {s : CEx L} {m : ℕ} {sh : Fin m → CEx L} {αS : ℝ} {pS : ℕ}
    {αG : ℝ} {pG : ℕ} (hcoef : |coef| ≤ 1 / (m.factorial : ℝ))
    (hS : TL c.t cut Cls (q ++ [0]) s → OK c (q ++ [0]) (wCut K cut s) ys.gens αS pS)
    (hG : TLG c.t cut Cls (q ++ [1]) (List.ofFn sh) →
      OK c (q ++ [1]) (∏ k, wCut K cut (sh k)) gs.gens αG pG)
    (h : TL c.t cut Cls q (.word coef s m sh)) :
    OK c q (wCut K cut (.word coef s m sh)) (AT.word cc sk iv x ys gs).gens
      ((2 ^ m / (m.factorial : ℝ)) * αS * αG) (pS + pG) := by
  cases h with
  | word _ hs hg =>
      have h1 := hS hs
      have h2 := hG hg
      have hv1 := wCut_nonneg H.K0 cut s
      have hv2 : 0 ≤ ∏ k, wCut K cut (sh k) :=
        Finset.prod_nonneg fun k _ => wCut_nonneg H.K0 cut (sh k)
      have h12 := OK.mul2 H.good (a := 0) (b := 1) (by norm_num) h1 h2 hv1 hv2
      have hα := OKr.alpha_nonneg H.good h12 (mul_nonneg hv1 hv2)
      have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      have hc0 : 0 ≤ |coef| * 2 ^ m := by positivity
      have hcm : |coef| * 2 ^ m ≤ 2 ^ m / (m.factorial : ℝ) := by
        calc |coef| * 2 ^ m ≤ 1 / (m.factorial : ℝ) * 2 ^ m :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 2 ^ m / (m.factorial : ℝ) := by ring
      have h3 := h12.smul H.good hc0 (α' := (2 ^ m / (m.factorial : ℝ)) * αS * αG)
        (by rw [mul_assoc (2 ^ m / (m.factorial : ℝ))]; exact mul_le_mul_of_nonneg_right hcm hα)
      refine (h3.cast rfl rfl rfl).mono (le_of_eq ?_)
      show |coef| * 2 ^ m * wCut K cut s * ∏ k, wCut K cut (sh k) = _
      ring

/-- **The coefficients of the PX words**: `|coef| ≤ 1/m!`. -/
theorem coef_le (P : Params) (X : State L) (s : Weak.Seed P X) (m : ℕ) :
    |Weak.coef P X s m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hf1 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos (m + 1)
  have hle : (m.factorial : ℝ) ≤ (m + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · simp only [Weak.coef]; rw [abs_of_nonneg (by positivity)]
  · simp only [Weak.coef]; rw [abs_of_nonneg (by positivity)]
  · simp only [Weak.coef]
    rw [abs_of_nonneg (by positivity), Nat.factorial_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hf]
    nlinarith
  · simp only [Weak.coef]
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hf hle
  · simp only [Weak.coef]; rw [abs_of_nonneg (by positivity)]

theorem zcoef_le (P : Params) (X : State L) (z : ZWord P X) :
    |z.coef| ≤ 1 / (z.1.factorial : ℝ) := by
  have hf : (0 : ℝ) < z.1.factorial := by exact_mod_cast Nat.factorial_pos z.1
  have hle : (z.1.factorial : ℝ) ≤ (z.1 + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ z.1)
  unfold ZWord.coef
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · have : (0 : ℝ) < (z.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos (z.1 + 1)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hf hle

/-! ## The pass -/

section Pass
variable (c K cut Cls) (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)

/-- **The facts about the state before the pass.** -/
structure PassFacts : Prop where
  inv : Inv c K cut Cls T e
  hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b
  sound : ∀ i, ceval (e.ord i) = (Y.st.ord.entry i).op
  res : ∀ i, ceval (cresEx P j e i) = Weak.R P Y.st i
  rnorm : ∀ i ∈ Weak.sel P Y.st,
    ‖Weak.R P Y.st i‖ ≤ Weak.Rweight P Y.st i * c.Γ ^ (Y.st.ord.entry i).grade
  crowd : ∀ i ∈ Weak.short P Y.st, Weak.Crowded P Y.st i →
    2 * ‖(Y.st.ord.entry i).op‖ ≤
      P.δaux ^ ((Y.st.ord.entry i).grade - Weak.reset P Y.st i) * (Y.st.ord.entry i).weight *
        c.Γ ^ (Weak.reset P Y.st i) * c.ε ^ (Weak.reset P Y.st i)
  cap : ∀ a : Weak.AccIx P Y.st, |Weak.cap P Y.st a.1.1 a.1.2| ≤ 1
  wOrd : ∀ i, 0 ≤ (Y.st.ord.entry i).weight
  wAtom : ∀ a, 0 ≤ (Y.st.atom a).weight
  δ0 : 0 ≤ P.δaux
  Ksh : 1 ≤ P.Ksh

variable {c K cut Cls P j T e}

theorem sub_child {t y : AT} {r : List ℕ} (hr : sub t r = some y) (a : ℕ) {z : AT}
    (hz : child y a = some z) : sub t (r ++ [a]) = some z := by
  rw [sub_append, hr]
  show (child y a).bind (fun c => sub c []) = some z
  rw [hz]; rfl

/-- **A colleague's principal**: uncut (IH, `offd`'s `2`), or crowded (the reserve, a strong leaf). -/
theorem prin_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) (a : Weak.AccIx P Y.st)
    {r : List ℕ} (hr : sub c.t r = some (prinT P T a.1.1))
    (h : TL c.t cut Cls r (.offd (e.ord a.1.1))) :
    OK c r (wCut K cut (.offd (e.ord a.1.1))) (prinT P T a.1.1).gens
      (2 * P.δaux ^ ((Y.st.ord.entry a.1.1).grade - Weak.reset P Y.st a.1.1) *
        (Y.st.ord.entry a.1.1).weight) (Weak.reset P Y.st a.1.1) := by
  set i := a.1.1 with hi
  obtain ⟨b, hb⟩ := F.hon i
  have hshort : i ∈ Weak.short P Y.st := (QUBxTreeRun.accIx_mem P a).1
  by_cases hc : Weak.Crowded P Y.st i
  · have hp : prinT P T i = .leaf .crowd (Weak.reset P Y.st i) Y.st.k
        (sitesN Y.st (Y.st.ord.entry i).book) := by
      simp only [prinT, hc, ↓reduceIte]
    rw [hp] at hr ⊢
    rw [hb] at h ⊢
    cases h with
    | offd hs _ => rw [hr] at hs; cases hs
    | crowd _ hcut =>
        have e1 : wCut K cut (.offd (.note (ordNote Y i) b)) = 2 * ‖(Y.st.ord.entry i).op‖ := by
          have : ceval b = (Y.st.ord.entry i).op := by rw [← F.sound i, hb]; rfl
          simp only [wCut, hcut, ↓reduceIte]
          rw [← this]; rfl
        rw [e1]
        have hcr := F.crowd i hshort hc
        set d := (Y.st.ord.entry i).grade - Weak.reset P Y.st i
        set R := Weak.reset P Y.st i
        have hX : 0 ≤ P.δaux ^ d * (Y.st.ord.entry i).weight * c.Γ ^ R :=
          mul_nonneg (mul_nonneg (pow_nonneg F.δ0 _) (F.wOrd i)) (pow_nonneg H.good.Γ0.le _)
        have he := eps_pow_le H.good R
        refine ok_strong H.good r 0 (by positivity) ?_
        calc 2 * ‖(Y.st.ord.entry i).op‖
            ≤ P.δaux ^ d * (Y.st.ord.entry i).weight * c.Γ ^ R * c.ε ^ R := hcr
          _ ≤ P.δaux ^ d * (Y.st.ord.entry i).weight * c.Γ ^ R * c.ε ^ ((R : ℝ) - c.κ * R) :=
              mul_le_mul_of_nonneg_left he hX
          _ ≤ 2 * (P.δaux ^ d * (Y.st.ord.entry i).weight * c.Γ ^ R *
                c.ε ^ ((R : ℝ) - c.κ * R)) := by
              have := mul_nonneg hX (Real.rpow_nonneg H.good.ε0.le ((R : ℝ) - c.κ * R))
              linarith
          _ = 2 * P.δaux ^ d * (Y.st.ord.entry i).weight * c.Γ ^ R *
                c.ε ^ ((R : ℝ) - c.κ * R) := by ring
  · have hp : prinT P T i = .split false (T.ord i) := by
      simp only [prinT, hc, ↓reduceIte]
    have hR : Weak.reset P Y.st i = (Y.st.ord.entry i).grade := Weak.reset_of_not_crowded P Y.st hc
    have h' : TL c.t cut Cls r (.offd (.note (ordNote Y i) b)) := hb ▸ h
    rw [hp] at hr ⊢
    cases h' with
    | crowd hs _ => rw [hr] at hs; cases hs
    | offd _ hX =>
        have hX' : TL c.t cut Cls (r ++ [0]) (e.ord i) := hb ▸ hX
        have hs0 := sub_child hr 0 (z := T.ord i) rfl
        have h1 := (F.inv.ord i (r ++ [0]) hs0 hX').up
        have h2 := h1.smul H.good (c0 := 2) (α' := 2 * P.δaux ^ ((Y.st.ord.entry i).grade -
          Weak.reset P Y.st i) * (Y.st.ord.entry i).weight) (by norm_num)
          (by rw [hR, Nat.sub_self, pow_zero, mul_one])
        exact h2.cast rfl rfl hR.symm

/-- **The connectors of a colleague**: IH on positive atoms, one per `ccons`. -/
theorem conns_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) :
    ∀ (l : List Y.st.aIdx) (r : List ℕ), (∀ a ∈ l, (Y.st.atom a).IsPos) →
      sub c.t r = some (cChain (l.map T.atom)) → TLC c.t cut Cls r (l.map e.atom) →
      OK c r (l.map fun a => wCut K cut (e.atom a)).prod (cChain (l.map T.atom)).gens
        (l.map fun a => (Y.st.atom a).weight).prod (l.map fun a => (Y.st.atom a).grade).sum
  | [], r, _, _, _ => ok_one H r
  | a :: l, r, hpos, hs, h => by
      rw [List.map_cons] at h
      cases h with
      | cons _ hX hrest =>
          have hsa := sub_child hs 0 (z := T.atom a) rfl
          have hsl := sub_child hs 1 (z := cChain (l.map T.atom)) rfl
          have h1 := F.inv.atom a (r ++ [0]) (hpos a (by simp)) hsa hX
          have h2 := conns_ok H F l (r ++ [1]) (fun b hb => hpos b (List.mem_cons_of_mem a hb))
            hsl hrest
          have hv2 : 0 ≤ (l.map fun a => wCut K cut (e.atom a)).prod :=
            List.prod_nonneg fun x hx => by
              obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact wCut_nonneg H.K0 cut _
          have h12 := OK.mul2 H.good (a := 0) (b := 1) (by norm_num) h1 h2
            (wCut_nonneg H.K0 cut _) hv2
          refine h12.cast rfl ?_ ?_
          · simp only [List.map_cons, List.prod_cons]
          · simp only [List.map_cons, List.sum_cons]

/-- **The colleagues of a word** (a `gcons` chain): per colleague `2^n |cap| K · 2 ≤ B K_sh`. -/
theorem gens_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) :
    ∀ (l : List (Weak.AccIx P Y.st)) (r : List ℕ),
      sub c.t r = some (gChain (l.map (genOf P T))) → TLG c.t cut Cls r (l.map (cshellEx P j e)) →
      OK c r (l.map fun a => wCut K cut (cshellEx P j e a)).prod (gChain (l.map (genOf P T))).gens
        (l.map fun a => Weak.tWeight P Y.st a.1.1 a.1.2).prod
        (l.map fun a => Weak.tGrade P Y.st a.1.1 a.1.2).sum
  | [], r, _, _ => ok_one H r
  | a :: l, r, hs, h => by
      rw [List.map_cons] at h
      have hx : cshellEx P j e a = .shell (sinfo P j Y a.1.1 a.1.2) (Weak.cap P Y.st a.1.1 a.1.2)
          (kz P Y.st a.1.1 a.1.2) (.offd (e.ord a.1.1)) a.1.2.conns.length (numD Y.st a.1.1 a.1.2)
          (fun k => e.atom (a.1.2.conns.get k)) := rfl
      rw [hx] at h
      cases h with
      | cons _ hP hC hR =>
          have hs0 := sub_child hs 0 (z := prinT P T a.1.1) rfl
          have hs1 := sub_child hs 1 (z := cChain (a.1.2.conns.map T.atom)) rfl
          have hs2 := sub_child hs 2 (z := gChain (l.map (genOf P T))) rfl
          rw [ofFn_get_map a.1.2.conns e.atom] at hC
          have h1 := prin_ok H F a hs0 hP
          have h2 := conns_ok H F a.1.2.conns (r ++ [1])
            (fun b hb => QUBxTreeRun.accIx_conn_pos P a hb) hs1 hC
          have h3 := gens_ok H F l (r ++ [2]) hs2 hR
          have hv1 := wCut_nonneg H.K0 cut (.offd (e.ord a.1.1))
          have hv2 : 0 ≤ (a.1.2.conns.map fun b => wCut K cut (e.atom b)).prod :=
            List.prod_nonneg fun x hx => by
              obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact wCut_nonneg H.K0 cut _
          have hv3 : 0 ≤ (l.map fun a => wCut K cut (cshellEx P j e a)).prod :=
            List.prod_nonneg fun x hx => by
              obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact wCut_nonneg H.K0 cut _
          have h123 := OK.mul3 H.good h1 h2 h3 hv1 hv2 hv3
          have hαr := OKr.alpha_nonneg H.good h3 hv3
          set i := a.1.1
          set tt := a.1.2
          set n := tt.conns.length
          set d := (Y.st.ord.entry i).grade - Weak.reset P Y.st i
          set αC := (tt.conns.map fun b => (Y.st.atom b).weight).prod
          set αr := (l.map fun a => Weak.tWeight P Y.st a.1.1 a.1.2).prod
          have hαC : 0 ≤ αC := List.prod_nonneg fun x hx => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact F.wAtom b
          have hn : n ≤ 2 := by
            show tt.conns.length ≤ 2
            cases tt <;> simp [ShellIx.conns]
          have h2n : (2 : ℝ) ^ n ≤ 4 := by
            calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
              _ = 4 := by norm_num
          have hcap := F.cap a
          have hc0 : 0 ≤ (2 : ℝ) ^ n * (|Weak.cap P Y.st i tt| * K) := by
            have := H.K0; positivity
          have hX : 0 ≤ P.δaux ^ d * (Y.st.ord.entry i).weight * αC * αr :=
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg F.δ0 _) (F.wOrd i)) hαC) hαr
          have hcK : (2 : ℝ) ^ n * (|Weak.cap P Y.st i tt| * K) * 2 ≤ 8 * K * P.Ksh := by
            have hK := H.K0
            have h1 : |Weak.cap P Y.st i tt| * K ≤ K := by nlinarith [abs_nonneg (Weak.cap P Y.st i tt)]
            have h2 : 0 ≤ |Weak.cap P Y.st i tt| * K := mul_nonneg (abs_nonneg _) hK
            nlinarith [F.Ksh]
          have h4 := h123.smul H.good hc0
            (α' := c.B * (Weak.tWeight P Y.st i tt * αr)) (by
              rw [H.B]
              unfold Weak.tWeight
              calc (2 : ℝ) ^ n * (|Weak.cap P Y.st i tt| * K) *
                    (2 * P.δaux ^ d * (Y.st.ord.entry i).weight * αC * αr)
                  = ((2 : ℝ) ^ n * (|Weak.cap P Y.st i tt| * K) * 2) *
                      (P.δaux ^ d * (Y.st.ord.entry i).weight * αC * αr) := by ring
                _ ≤ (8 * K * P.Ksh) * (P.δaux ^ d * (Y.st.ord.entry i).weight * αC * αr) :=
                    mul_le_mul_of_nonneg_right hcK hX
                _ = 8 * K * (P.Ksh * P.δaux ^ d * (Y.st.ord.entry i).weight * αC * αr) := by ring)
          have h5 := h4.succ
          refine (h5.cast rfl ?_ ?_).mono (le_of_eq ?_)
          · rw [List.map_cons, List.prod_cons]
          · rw [List.map_cons, List.sum_cons]; unfold Weak.tGrade; ring
          · rw [List.map_cons, List.prod_cons]
            show 2 ^ n * (|Weak.cap P Y.st i tt| * K) * wCut K cut (.offd (e.ord i)) *
                (∏ k : Fin n, wCut K cut (e.atom (tt.conns.get k))) * _ = _
            rw [← Fin.prod_ofFn (fun k : Fin n => wCut K cut (e.atom (tt.conns.get k))),
              ofFn_get_map tt.conns (fun b => wCut K cut (e.atom b))]
            ring

/-- The colleagues of a word, as a `Fin`-indexed family. -/
theorem shells_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) {m : ℕ}
    (ws : Fin m → Weak.AccIx P Y.st) {r : List ℕ} (hs : sub c.t r = some (gensOf P T ws))
    (h : TLG c.t cut Cls r (List.ofFn fun k => cshellEx P j e (ws k))) :
    OK c r (∏ k, wCut K cut (cshellEx P j e (ws k))) (gensOf P T ws).gens
      (∏ k, Weak.tWeight P Y.st (ws k).1.1 (ws k).1.2)
      (∑ k, Weak.tGrade P Y.st (ws k).1.1 (ws k).1.2) := by
  have hl : (List.ofFn fun k => cshellEx P j e (ws k)) = (List.ofFn ws).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [hl] at h
  have h1 := gens_ok H F (List.ofFn ws) r hs h
  refine h1.cast rfl ?_ ?_ |>.mono (le_of_eq ?_)
  · rw [List.map_ofFn, Fin.prod_ofFn]; rfl
  · rw [List.map_ofFn, Fin.sum_ofFn]; rfl
  · rw [List.map_ofFn, Fin.prod_ofFn]; rfl

/-- **A residual leaf** (`R_g`): a stop of mass `p` at its leaf, `‖R_g‖ ≤ M(R_weight, p)`. -/
theorem res_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) {i : Y.st.ord.idx}
    (hi : i ∈ Weak.sel P Y.st) {r : List ℕ} {cc : ℕ} {iv : Finset ℕ}
    (hs : sub c.t r = some (.leaf .res (Y.st.ord.entry i).grade cc iv)) (g : ℕ) :
    OK c r (wCut K cut (cresEx P j e i)) g (Weak.Rweight P Y.st i) (Y.st.ord.entry i).grade := by
  have e1 : wCut K cut (cresEx P j e i) = ‖Weak.R P Y.st i‖ := by
    rw [← F.res i]; rfl
  rw [e1]
  exact ok_stop H.good hs (H.res r _ _ _ hs) g rfl (norm_nonneg _) (F.rnorm i hi)

/-- **The seed of a PX word**, by kind. -/
theorem seed_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) (s : Weak.Seed P Y.st)
    {r : List ℕ} (hs : sub c.t r = some (seedT P T s)) (h : TL c.t cut Cls r (cseedEx P j e s)) :
    OK c r (wCut K cut (cseedEx P j e s)) (seedT P T s).gens (Weak.sWeight P Y.st s)
      (Y.st.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact F.inv.ord i r hs h
  · change TL c.t cut Cls r (.pinch (e.ord i)) at h
    change sub c.t r = some (.split true (T.ord i)) at hs
    cases h with
    | pinch _ hX =>
        have h1 := (F.inv.ord i (r ++ [0]) (sub_child hs 0 rfl) hX).up
        exact h1
  · change TL c.t cut Cls r (.offd (e.ord i)) at h
    change sub c.t r = some (.split false (T.ord i)) at hs
    obtain ⟨b, hb⟩ := F.hon i
    have h' : TL c.t cut Cls r (.offd (.note (ordNote Y i) b)) := hb ▸ h
    cases h' with
    | offd _ hX =>
        have hX' : TL c.t cut Cls (r ++ [0]) (e.ord i) := hb ▸ hX
        have h1 := (F.inv.ord i (r ++ [0]) (sub_child hs 0 rfl) hX').up
        exact h1.smul H.good (c0 := 2) (α' := 2 * (Y.st.ord.entry i).weight) (by norm_num) le_rfl
    | crowd hs' _ => rw [hs] at hs'; cases hs'
  · have hi : i ∈ Weak.sel P Y.st := (Finset.mem_filter.1 hv.1).1
    exact res_ok H F hi hs _
  · exact F.inv.ord i r hs h

/-- **A PX word** (ordinary words and `R`-words). -/
theorem pxword_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) (w : Weak.Word P Y.st)
    {r : List ℕ} (hs : sub c.t r = some (wordT P T w)) (h : TL c.t cut Cls r (cwordEx P j e w)) :
    OK c r (wCut K cut (cwordEx P j e w)) (wordT P T w).gens (Weak.wWeight P Y.st w)
      (Weak.wGrade P Y.st w) := by
  have h1 := word_ok (cc := Y.st.k) (sk := skOf w.2.1.1.1.2) (iv := sitesN Y.st (Weak.wBook P Y.st w))
    (x := ((Y.st.ord.entry w.2.1.1.1.1).anchor : ℕ)) (ys := seedT P T w.2.1.1)
    (gs := gensOf P T w.2.1.2) H (coef_le P Y.st w.2.1.1 w.1)
    (fun hX => seed_ok H F w.2.1.1 (sub_child hs 0 rfl) hX)
    (fun hX => shells_ok H F w.2.1.2 (sub_child hs 1 rfl) hX) h
  exact h1

/-- **A `q`-word** (W10′): coefficient `1/m!`, seed an old pending record. -/
theorem qword_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) (w : QWord P Y.st)
    {r : List ℕ} (hs : sub c.t r = some (qwordT P T w))
    (h : TL c.t cut Cls r (.word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1
      (fun k => cshellEx P j e (w.shells k)))) :
    OK c r (wCut K cut (.word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1
      (fun k => cshellEx P j e (w.shells k)))) (qwordT P T w).gens w.weight w.grade := by
  have hf : (0 : ℝ) < w.1.factorial := by exact_mod_cast Nat.factorial_pos w.1
  exact word_ok H (by rw [abs_of_nonneg (by positivity)])
    (fun hX => F.inv.pend w.seed _ (sub_child hs 0 rfl) hX)
    (fun hX => shells_ok H F w.shells (sub_child hs 1 rfl) hX) h

/-- **A (ZN) word**: coefficient `≤ 1/m!`, seed the residual leaf. -/
theorem zword_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e) (z : ZWord P Y.st)
    {r : List ℕ} (hs : sub c.t r = some (zwordT P T z))
    (h : TL c.t cut Cls r (.word z.coef (cresEx P j e z.seed) z.1
      (fun k => cshellEx P j e (z.shells k)))) :
    OK c r (wCut K cut (.word z.coef (cresEx P j e z.seed) z.1
      (fun k => cshellEx P j e (z.shells k)))) (zwordT P T z).gens z.weight z.grade :=
  word_ok H (zcoef_le P Y.st z)
    (fun _ => res_ok H F z.seed_sel (sub_child hs 0 rfl) _)
    (fun hX => shells_ok H F z.shells (sub_child hs 1 rfl) hX) h

/-- **The ordinary records after the pass.** -/
theorem passOrd_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e)
    (x : (gpassZ P Y).st.ord.idx) {r : List ℕ} (hs : sub c.t r = some (passOrd P T x))
    (h : TL c.t cut Cls r (cexPassOrd P j e x)) :
    OK c r (wCut K cut (cexPassOrd P j e x)) (passOrd P T x).gens
      ((gpassZ P Y).st.ord.entry x).weight ((gpassZ P Y).st.ord.entry x).grade := by
  rcases x with i | w
  · exact F.inv.ord i.1 r hs h
  · exact pxword_ok H F w.1 hs h

/-- **The pending records after the pass.** -/
theorem passPend_ok (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e)
    (x : (gpassZ P Y).st.pend.idx) {r : List ℕ} (hs : sub c.t r = some (passPend P T x))
    (h : TL c.t cut Cls r (cexPassPend P j e x)) :
    OK c r (wCut K cut (cexPassPend P j e x)) (passPend P T x).gens
      ((gpassZ P Y).st.pend.entry x).weight ((gpassZ P Y).st.pend.entry x).grade := by
  rcases x with ((q | i | w | w) | z)
  · exact F.inv.pend q r hs h
  · exact res_ok H F i.2 hs _
  · exact pxword_ok H F w.1 hs h
  · exact qword_ok H F w hs h
  · exact zword_ok H F z hs h

/-- **The positive atoms after the pass.** -/
theorem passAtom_ok (F : PassFacts c K cut Cls P j T e)
    (x : (gpassZ P Y).st.aIdx) (hx : ((gpassZ P Y).st.atom x).IsPos) {r : List ℕ}
    (hs : sub c.t r = some (passAtom P T x)) (h : TL c.t cut Cls r (cexPassAtom P e x)) :
    OK c r (wCut K cut (cexPassAtom P e x)) (passAtom P T x).gens
      ((gpassZ P Y).st.atom x).weight ((gpassZ P Y).st.atom x).grade := by
  rcases x with a | i
  · exact F.inv.atom a r hx hs h
  · change TL c.t cut Cls r (.pinch (e.ord i.1)) at h
    change sub c.t r = some (.split true (T.ord i.1)) at hs
    cases h with
    | pinch _ hX => exact (F.inv.ord i.1 (r ++ [0]) (sub_child hs 0 rfl) hX).up

end Pass

/-! ## The step -/

section Step
variable (c K cut Cls) (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)
  (g : GData (gpassZ P Y))

/-- **The facts about the output of the step** (used at cut notes only): J6 and masses = grades. -/
structure OutFacts : Prop where
  sound : ∀ x, ceval (((e.pass P j).step g).ord x) = (g.out.st.ord.entry x).op
  soundP : ∀ x, ceval (((e.pass P j).step g).pend x) = (g.out.st.pend.entry x).op
  soundA : ∀ x, ceval (((e.pass P j).step g).atom x) = (g.out.st.atom x).op
  j6 : ∀ x, ‖(g.out.st.ord.entry x).op‖ ≤ (g.out.st.ord.entry x).weight * c.Γ ^
    (g.out.st.ord.entry x).grade
  j6P : ∀ x, ‖(g.out.st.pend.entry x).op‖ ≤ (g.out.st.pend.entry x).weight * c.Γ ^
    (g.out.st.pend.entry x).grade
  j6A : ∀ x, (g.out.st.atom x).IsPos → ‖(g.out.st.atom x).op‖ ≤ (g.out.st.atom x).weight * c.Γ ^
    (g.out.st.atom x).grade
  mass : MassOK (stepTrees g (passTrees P T))
  T1 : ‖(g.Tall : Op L)‖ ≤ 1
  T1' : ‖star (g.Tall : Op L)‖ ≤ 1

variable {c K cut Cls P j T e g}

theorem norm_inner_le (F : OutFacts c P j T e g) {X : CEx L} :
    ‖ceval X‖ ≤ ‖ceval (.conj (g.Tall : Op L) X)‖ := by
  rw [ceval_conj]
  set U := (g.Tall : Op L)
  have hu : star U * U = 1 := Unitary.star_mul_self_of_mem g.Tall.2
  have e1 : ceval X = star U * (U * ceval X * star U) * U := by
    rw [show star U * (U * ceval X * star U) * U = (star U * U) * ceval X * (star U * U) by
      noncomm_ring, hu, one_mul, mul_one]
  calc ‖ceval X‖ = ‖star U * (U * ceval X * star U) * U‖ := by rw [← e1]
    _ ≤ ‖star U‖ * ‖U * ceval X * star U‖ * ‖U‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖U * ceval X * star U‖ * 1 := by gcongr; exact F.T1'; exact F.T1
    _ = ‖U * ceval X * star U‖ := by ring

/-- **CORE through one pass and one gated step.** -/
theorem inv_step (H : Hyp c K Cls) (F : PassFacts c K cut Cls P j T e)
    (G : OutFacts c P j T e g) :
    Inv c K cut Cls (stepTrees g (passTrees P T)) ((e.pass P j).step g) where
  ord := by
    intro x q hs h
    have hm := G.mass.ord x
    have hJ := G.j6 x
    rw [← G.sound x] at hJ
    rcases x with x | x
    · -- a record of the pass, carried
      change TL c.t cut Cls q (.note _ (.conj (g.Tall : Op L)
        (.note (ordNote (gpassZ P Y) x) (cexPassOrd P j e x)))) at h
      refine ok_note H hs hm hJ (fun h1 => ?_) h
      refine ok_conj H G.T1 G.T1' (fun h2 => ?_) h1
      refine ok_note H hs hm ((norm_inner_le G).trans hJ) (fun h3 => ?_) h2
      exact passOrd_ok H F x hs h3
    · -- a released pending record
      change TL c.t cut Cls q (.note _ (.conj (g.Tall : Op L)
        (.note (pendNote (gpassZ P Y) x.1) (cexPassPend P j e x.1)))) at h
      refine ok_note H hs hm hJ (fun h1 => ?_) h
      refine ok_conj H G.T1 G.T1' (fun h2 => ?_) h1
      refine ok_note H hs hm ((norm_inner_le G).trans hJ) (fun h3 => ?_) h2
      exact passPend_ok H F x.1 hs h3
  pend := by
    intro x q hs h
    have hm := G.mass.pend x
    have hJ := G.j6P x
    rw [← G.soundP x] at hJ
    change TL c.t cut Cls q (.note _ (.conj (g.Tall : Op L)
      (.note (pendNote (gpassZ P Y) x.1) (cexPassPend P j e x.1)))) at h
    refine ok_note H hs hm hJ (fun h1 => ?_) h
    refine ok_conj H G.T1 G.T1' (fun h2 => ?_) h1
    refine ok_note H hs hm ((norm_inner_le G).trans hJ) (fun h3 => ?_) h2
    exact passPend_ok H F x.1 hs h3
  atom := by
    intro x q hpos hs h
    have hm := G.mass.atom x
    have hJ := G.j6A x hpos
    rw [← G.soundA x] at hJ
    rcases x with x | τ
    · change TL c.t cut Cls q (.note _ (.note (atomNote (gpassZ P Y) x.1) (cexPassAtom P e x.1)))
        at h
      refine ok_note H hs hm hJ (fun h1 => ?_) h
      refine ok_note H hs hm hJ (fun h2 => ?_) h1
      exact passAtom_ok F x.1 hpos hs h2
    · obtain ⟨p, y, α, I0, hk⟩ := hpos
      cases hk

end Step

end Gen

end QPBXTCWeightCore

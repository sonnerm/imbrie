import imbrie.QPCodexTerminalLive
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # Terminal charges on the physical tree

At a non-fresh terminal shell, its principal contains no exposed shell.
The principal mass can therefore pay a charge at this occurrence. The
connector trees and the remaining colleagues keep their own budgets.
The induction follows the construction of the physical records so that
the tag, reset and creation clock refer to the same accepted shell. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPT2Cover
open QPBXT QPBXTC QPBXM QUBxTree QUY1Tree QPLiveM

namespace QPCodex

variable {L : ℕ}

/-- The actual terminal ledger with multiplicities, evaluated at an entry weight. -/
def terminalSum (w : Ent L → ℕ) (cut : Note L → Bool) (fr : Bool) (b : ℕ) (e : CEx L) : ℕ :=
  ((entriesOf true (shellLives cut fr b e)).map w).sum

private theorem lives_nil (cut : Note L → Bool) :
    ∀ fr b (e : CEx L), QPBXTCSel.nSh cut e = 0 → shellLives cut fr b e = []
  | _, _, .tex _, _ | _, _, .leaf .., _ | _, _, .res .., _ => rfl
  | fr, b, .pinch e, h | fr, b, .offd e, h | fr, b, .conj _ e, h => lives_nil cut fr b e h
  | fr, b, .note m e, h => by
    by_cases hm : cut m
    · simp [shellLives, hm]
    · simpa only [shellLives, hm, Bool.false_eq_true, ite_false] using
        lives_nil cut fr b e (by simpa only [QPBXTCSel.nSh, hm, Bool.false_eq_true, ite_false] using h)
  | fr, b, .word _ s m sh, h => by
    change QPBXTCSel.nSh cut s + ∑ k, QPBXTCSel.nSh cut (sh k) = 0 at h
    have hs := lives_nil cut fr b s (by omega)
    have hk (k : Fin m) : shellLives cut fr b (sh k) = [] := by
      have := Finset.single_le_sum (f := fun z => QPBXTCSel.nSh cut (sh z))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      exact lives_nil cut fr b (sh k) (by omega)
    simp [shellLives, hs, hk]
  | _, _, .shell .., h => by simp [QPBXTCSel.nSh] at h

namespace TerminalScale

private structure Budget (L : ℕ) where
  weight : Ent L → ℕ
  denom : ℕ
  coeff : ℕ
  root : AT
  cut : Note L → Bool
  cls : List ℕ → Prop

variable (B : Budget L)

private abbrev cost := terminalSum B.weight B.cut

private def total (fr : Bool) (b : ℕ) (es : List (CEx L)) :=
  (es.map (cost B fr b)).sum

private theorem word_cost {fr b c s m sh} :
    cost B fr b (.word c s m sh) = cost B fr b s + total B fr b (List.ofFn sh) := by
  simp only [cost, terminalSum, entriesOf, shellLives, List.filterMap_append, List.filterMap_flatten,
    List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, total, List.map_ofFn,
    Function.comp_def]

private theorem shell_cost {fr b σ c κ p n nums cs} :
    cost B fr b (.shell σ c κ p n nums cs) =
      (if !fr && decide (QPBXTCSel.nSh B.cut p = 0) then B.weight (σ.S, σ.clock, b)
       else cost B false σ.clock p) + total B true σ.clock (List.ofFn cs) := by
  cases fr <;> by_cases ht : QPBXTCSel.nSh B.cut p = 0 <;>
    simp [cost, terminalSum, entriesOf, shellLives, List.filterMap_flatten,
      List.map_flatten, List.sum_flatten, total, List.map_ofFn, Function.comp_def, ht,
      lives_nil B.cut false σ.clock p]

private def record (y : AT) (e : CEx L) : Prop :=
  ∀ p, sub B.root p = some y → TL B.root B.cut B.cls p e →
    ∀ fr b, B.denom * cost B fr b e ≤ B.coeff * y.mass

private def colleagues (gs : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub B.root p = some gs → TLG B.root B.cut B.cls p es →
    ∀ fr b, B.denom * total B fr b es ≤ B.coeff * gs.mass

private def connectors (cs : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub B.root p = some cs → TLC B.root B.cut B.cls p es →
    ∀ fr b, B.denom * total B fr b es ≤ B.coeff * cs.mass

private structure Ledger {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, record B (T.ord i) (e.ord i)
  pend : ∀ i, record B (T.pend i) (e.pend i)
  atom : ∀ i, record B (T.atom i) (e.atom i)

variable {B}

private theorem note {y : AT} {e : CEx L} {m : Note L} (h : record B y e) :
    record B y (.note m e) := by
  intro p hp ht fr b
  cases ht with
  | noteCut ht _ => simp [cost, terminalSum, shellLives, ht, entriesOf]
  | note hf he _ =>
    simpa only [cost, terminalSum, shellLives, hf, Bool.false_eq_true, ite_false] using h p hp he fr b

private theorem conj {y : AT} {e : CEx L} {U : Op L} (h : record B y e) :
    record B y (.conj U e) := by
  intro p hp ht fr b
  cases ht with | conj he => exact h p hp he fr b

private theorem pinch {y : AT} {e : CEx L} (h : record B y e) :
    record B (.split true y) (.pinch e) := by
  intro p hp ht fr b
  cases ht with | pinch _ he => exact h _ (QPBXTCSel.sub_child hp 0) he fr b

private theorem offd {y : AT} {e : CEx L} (h : record B y e) :
    record B (.split false y) (.offd e) := by
  intro p hp ht fr b
  cases ht with
  | offd _ he => exact h _ (QPBXTCSel.sub_child hp 0) he fr b
  | crowd hc _ => rw [hp] at hc; cases hc

private theorem opaqueLeaf {y : AT} {k} {U : Op L} : record B y (.leaf k U) := by
  intro _ _ _ fr b
  simp [cost, terminalSum, shellLives, entriesOf]

private theorem residual {y : AT} {lg e n sh D} : record B y (.res lg e n sh D) := by
  intro _ _ _ fr b
  simp [cost, terminalSum, shellLives, entriesOf]

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : record B ys s) (hg : colleagues B gs (List.ofFn sh)) :
    record B (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht fr b
  cases ht with | word _ hseed hgens =>
    rw [word_cost, AT.mass, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (hs _ (QPBXTCSel.sub_child hp 0) hseed fr b)
      (hg _ (QPBXTCSel.sub_child hp 1) hgens fr b)

private theorem crowd {ms k iv} {e : CEx L} : record B (.leaf .crowd ms k iv) (.offd e) := by
  intro p hp ht fr b
  cases ht with
  | offd hs _ => rw [hp] at hs; cases hs
  | crowd _ hc => simp [cost, terminalSum, shellLives, entriesOf, hc]

section Pass
variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ) (h : Ledger B T e)

include h

private theorem principal (i : Y.st.ord.idx) : record B (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact crowd
  · exact offd (h.ord i)

private theorem connList : ∀ l : List Y.st.aIdx,
    connectors B (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _, _, _ => by simp [total]
  | a :: l, p, hp, ht, fr, b => by
    cases ht with | cons _ he hrest =>
      have hh := h.atom a _ (QPBXTCSel.sub_child hp 0) he fr b
      have hr := connList l _ (QPBXTCSel.sub_child hp 1) hrest fr b
      simpa only [List.map_cons, total, List.sum_cons, Nat.mul_add, cChain, AT.mass] using
        Nat.add_le_add hh hr

variable (hpay : ∀ (a : Weak.AccIx P Y.st) b,
  B.denom * B.weight ((sinfo P k Y a.1.1 a.1.2).S, k, b) ≤ B.coeff * (prinT P T a.1.1).mass)

include hpay

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    colleagues B (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _, _, _ => by simp [total]
  | a :: l, p, hp, ht, fr, b => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    cases ht with | cons _ hpr hcs hrest =>
      have hpr' := principal P h a.1.1 _ (QPBXTCSel.sub_child hp 0) hpr false k
      rw [QPBXTCLink.ofFn_get_map] at hcs
      have hc := connList h _ _ (QPBXTCSel.sub_child hp 1) hcs true k
      have hr := genList l _ (QPBXTCSel.sub_child hp 2) hrest fr b
      change B.denom * (cost B fr b (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
          (fun i => e.atom (a.1.2.conns.get i))) + total B fr b (l.map (cshellEx P k e))) ≤
        B.coeff * (((prinT P T a.1.1).mass + (cChain (a.1.2.conns.map T.atom)).mass) +
          (gChain (l.map (genOf P T))).mass)
      rw [shell_cost, QPBXTCLink.ofFn_get_map]
      simp only [Nat.mul_add, sinfo]
      apply Nat.add_le_add _ hr
      apply Nat.add_le_add _ hc
      split
      · exact hpay a b
      · exact hpr'

private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    colleagues B (gensOf P T w) (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h hpay _

omit hpay in
private theorem seed (s : Weak.Seed P Y.st) : record B (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, _⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact residual
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st) : record B (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h _) (gens P k h hpay _)

private theorem pass : Ledger B (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact note (h.ord i.1)
    · exact note (passWord P k h hpay w.1)
  pend := by
    rintro ((q | i | w | w) | z)
    · exact note (h.pend q)
    · exact note residual
    · exact note (passWord P k h hpay w.1)
    · exact note (word (h.pend w.seed) (gens P k h hpay w.shells))
    · exact note (word residual (gens P k h hpay z.shells))
  atom := by
    rintro (a | i)
    · exact note (h.atom a)
    · exact note (pinch (h.ord i.1))

end Pass

private theorem step {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y) (h : Ledger B T e) :
    Ledger B (stepTrees g T) (e.step g) where
  ord := by
    rintro (i | q)
    · exact note (conj (h.ord i))
    · exact note (conj (h.pend q.1))
  pend q := note (conj (h.pend q.1))
  atom := by
    rintro (a | τ)
    · exact note (h.atom a.1)
    · exact note opaqueLeaf

private theorem start (Y : GState L) : Ledger B (startTrees Y) (CExP.start Y) :=
  ⟨fun _ => note opaqueLeaf, fun _ => note opaqueLeaf, fun _ => note opaqueLeaf⟩

private theorem run {F : RuleFam} {γ : ℝ} {ω : Disorder}
    (J : ℕ) (hpay : ∀ k < J, ∀ (a : Weak.AccIx (F.Pr γ ω) (St F γ ω L k)) b,
      B.denom * B.weight ((sinfo (F.Pr γ ω) k (F.runAt γ ω L k).1 a.1.1 a.1.2).S, k, b) ≤
        B.coeff * (prinT (F.Pr γ ω) (runTrees F γ ω L k) a.1.1).mass) :
    ∀ k, k ≤ J → Ledger B (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0, _ => start _
  | k + 1, hk => step _ (pass _ k (run J hpay k (by omega)) (hpay k hk))

end TerminalScale

open TerminalScale

/-- A charge on each non-fresh terminal occurrence is paid once if its value at
each accepted shell is bounded by that shell's principal reset. Only steps
strictly before the root enter the hypothesis. The cut may be any physical
tree link of the ordinary root record. -/
theorem terminalSum_le_of_reset {F : RuleFam} {γ C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) {ω : Disorder} (hω : AJGood.UnitBox ω)
    {j : ℕ} (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    {cut : Note L → Bool} {cls : List ℕ → Prop}
    (ht : TL (QPBXY.rootT F γ L ω j i) cut cls [] ((texCAt F γ ω L j).ord i))
    (w : Ent L → ℕ) (D M : ℕ)
    (hw : ∀ k < j, ∀ (a : Weak.AccIx (F.Pr γ ω) (St F γ ω L k)) b,
      D * w ((sinfo (F.Pr γ ω) k (F.runAt γ ω L k).1 a.1.1 a.1.2).S, k, b) ≤
        M * Weak.reset (F.Pr γ ω) (St F γ ω L k) a.1.1) :
    D * terminalSum w cut true (j + 1) (texShellAtC F γ ω L j i t) ≤ M * grade F γ ω L j i := by
  let B : Budget L := ⟨w, D, M, QPBXY.rootT F γ L ω j i, cut, cls⟩
  have hm k := (QUBxTreeRun.good_runTrees h hω L k).mord
  have hB := run (B := B) (F := F) (γ := γ) (ω := ω) j (by
    intro k hk a b
    change D * w _ ≤ M * (prinT _ _ _).mass
    rw [QUBxTreeRun.mass_prinT _ _ (hm k)]
    exact hw k hk a b) j le_rfl
  have hr := hB.ord i [] rfl ht false j
  change D * terminalSum w cut false j ((texCAt F γ ω L j).ord i) ≤
    M * ((runTrees F γ ω L j).ord i).mass at hr
  rw [hm j i] at hr
  simpa [texShellAtC, rootC, terminalSum, shellLives, sinfo] using hr

end QPCodex

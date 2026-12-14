import imbrie.QAEncoderFlatPhysical
import imbrie.QAEncoderAnchorLedger
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree

/-! # One recurrence for all packed displacement charges

A word increases the inherited allowance by six. A subsequent rotation
increases it by one. Each creation pays for local shell data and the
sweep to the next generator at the same clock.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPT2Cover QPBXTC QUBxTree

namespace QAEncoder.Flat.Meter
variable {L : ℕ} {f : Frame L} {root : AT} {cls : List ℕ → Prop}

private def Budget (f : Frame L) (root : AT) (cls : List ℕ → Prop)
    (k d : ℕ) (y : AT) (e : CEx L) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → TL root f.cut cls p e → Bound f d e (rate k * y.mass)

private def Branches (root : AT) (rel : List ℕ → List (CEx L) → Prop)
    (R : CEx L → ℝ → Prop) (b : ℝ) (y : AT) (es : List (CEx L)) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → rel p es → Anchors.Split R es (b * y.mass)

private structure Ledger (f : Frame L) (root : AT) (cls : List ℕ → Prop)
    (k d : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, Budget f root cls k d (T.ord i) (e.ord i)
  pend : ∀ i, Budget f root cls k d (T.pend i) (e.pend i)
  atom : ∀ i, Budget f root cls k d (T.atom i) (e.atom i)

variable {b d : ℕ}

private theorem advance {y : AT} {e : CEx L} (h : Budget f root cls b d y e) :
    Budget f root cls (b+1) (d+6) y e :=
  fun p hp ht => (h p hp ht).mono (Nat.le_add_right _ _)
    (mul_le_mul_of_nonneg_right (monotone_step b) (Nat.cast_nonneg _))

private theorem free (y : AT) (b : ℕ) : 0 ≤ rate b * (y.mass : ℝ) :=
  mul_nonneg (rate_nonneg _) (Nat.cast_nonneg _)

private theorem stamp {y : AT} {e : CEx L} {m : QPBXM.Note L} (h : Budget f root cls b d y e) :
    Budget f root cls b d y (.note m e) := by
  intro p hp ht
  cases ht with
  | noteCut hc _ => exact Bound.hidden (free _ _) (by simp only [labelingsC, stdPlanC, hc, ↓reduceIte])
  | note hc he _ =>
    apply (h p hp he).unary
    intro τ hτ
    rw [labelingsC,ite_eq_right (show ¬ (stdPlanC f.cut).cut m = true from by
      exact Bool.eq_false_iff.mp hc)] at hτ
    obtain ⟨_,_,_,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
    refine ⟨_,_,_,_,_,?_,ha,rfl⟩
    intro _ h'
    cases h'

private theorem rotate {y : AT} {e : CEx L} {V : Op L} (h : Budget f root cls b d y e) :
    Budget f root cls b (d+1) y (.conj V e) := by
  intro p hp ht
  cases ht with | conj he => exact (h p hp he).rotate

private theorem promote {y : AT} {e : CEx L} (h : Budget f root cls b d y e) :
    Budget f root cls b (d+1) y e :=
  fun p hp ht => (h p hp ht).mono (Nat.le_succ _) le_rfl

private theorem pinch {y : AT} {e : CEx L} (h : Budget f root cls b d y e) :
    Budget f root cls b d (.split true y) (.pinch e) := by
  intro p hp ht
  cases ht with | pinch _ he =>
    apply (h _ (QPBXTCSel.sub_child hp 0) he).unary
    intro τ hτ
    obtain ⟨_,_,_,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
    refine ⟨_,_,_,_,_,?_,ha,rfl⟩
    intro _ h'
    cases h'

theorem Bound.offd {e : CEx L} {x : ℝ} (h : Bound f b e x) : Bound f b (.offd e) x := by
  apply h.unary
  intro τ hτ
  obtain ⟨_,_,_,ha,rfl⟩ := QPBXLabInj.mem_unItems hτ
  refine ⟨_,_,_,_,_,?_,ha,rfl⟩
  intro _ h'
  cases h'

private theorem offd {y : AT} {e : CEx L} (h : Budget f root cls b d y e) :
    Budget f root cls b d (.split false y) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd _ he => exact (h _ (QPBXTCSel.sub_child hp 0) he).offd
  | crowd hc _ => rw [hp] at hc; cases hc

private theorem leaf {y : AT} {k} {V : Op L} : Budget f root cls b d y (.leaf k V) :=
  fun _ _ _ => Bound.hidden (free _ _) rfl

private theorem residual {y : AT} {lg e n sh D} : Budget f root cls b d y (.res lg e n sh D) :=
  fun _ _ _ => Bound.hidden (free _ _) rfl

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : Budget f root cls b (7*b) ys s)
    (hg : Branches root (TLG root f.cut cls) (Gen f b) (middle b) gs (List.ofFn sh))
    (hw : Wide f (.word coef s n sh) (ys.mass + gs.mass)) :
    Budget f root cls (b+1) (7*b+6) (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht
  cases ht with | word _ hseed hgens =>
    obtain ⟨bs,hbs,hcost⟩ := hg _ (QPBXTCSel.sub_child hp 1) hgens _ sh rfl
    have hx := bound_word b (cc := coef) (hs _ (QPBXTCSel.sub_child hp 0) hseed)
      hbs (n := ys.mass + gs.mass) hw
    refine hx.mono le_rfl ?_
    rw [AT.mass]
    have hh := mul_le_mul_of_nonneg_right (middle_next b)
      (Nat.cast_nonneg (α := ℝ) (ys.mass + gs.mass))
    refine le_trans ?_ hh
    rw [add_mul, Nat.cast_add, mul_add (middle b)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (rate_mid b) (Nat.cast_nonneg _))
      hcost) le_rfl

private theorem crowd {ms k iv} {e : CEx L} :
    Budget f root cls b d (.leaf .crowd ms k iv) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd hs _ => rw [hp] at hs; cases hs
  | crowd _ hc => exact (Bound.hidden (free _ _) (by simp only [labelingsC, stdPlanC, hc, ↓reduceIte])).offd

section Pass
variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ)
    (h : Ledger f root cls k (7*k) T e)
include h

private theorem principal (i : Y.st.ord.idx) :
    Budget f root cls k (7*k) (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact crowd
  · exact offd (h.ord i)

private theorem connList : ∀ l : List Y.st.aIdx,
    Branches root (TLC root f.cut cls) (Bound f (7*k)) (rate k) (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _ => Anchors.Split.nil (free _ _)
  | a :: l, _, hp, ht => by
    cases ht with | cons _ he hrest =>
      have hh := h.atom a _ (QPBXTCSel.sub_child hp 0) he
      have hr := connList l _ (QPBXTCSel.sub_child hp 1) hrest
      refine Anchors.Split.cons hh hr ?_
      simp only [List.map_cons,cChain,AT.mass,Nat.cast_add,mul_add,le_refl]

variable (hpay : ∀ a : Weak.AccIx P Y.st, Creation f P k T e a)
include hpay

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    Branches root (TLG root f.cut cls) (Gen f k) (middle k)
      (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _ => Anchors.Split.nil (by simp only [List.map_nil, QUBxTree.gChain, AT.mass, Nat.cast_zero, mul_zero, le_refl])
  | a :: l, _, hp, ht => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    cases ht with | cons _ hpr hcs hrest =>
      have hpr' := principal P k h a.1.1 _ (QPBXTCSel.sub_child hp 0) hpr
      have hc := connList k h a.1.2.conns _ (QPBXTCSel.sub_child hp 1) (by
        rw [QPBXTCLink.ofFn_get_map] at hcs; exact hcs)
      obtain ⟨bs,hbs,hcost⟩ := hc _ (fun i => e.atom (a.1.2.conns.get i))
        (QPBXTCLink.ofFn_get_map _ _)
      have hr := genList l _ (QPBXTCSel.sub_child hp 2) hrest
      have hh := hpay a
      have hx : Gen f k (cshellEx P k e a) (middle k * (prinT P T a.1.1).mass + ∑ i, bs i) :=
        bound_generator _ hpr' hbs hh.cover hh.nonempty (ShellIx.conns_length _) hh.scale
      refine Anchors.Split.cons hx hr ?_
      change _ ≤ middle k * (((prinT P T a.1.1).mass + (cChain (a.1.2.conns.map T.atom)).mass +
          (QUBxTree.gChain (l.map (genOf P T))).mass : ℕ) : ℝ)
      simp only [Nat.cast_add,mul_add]
      exact add_le_add (add_le_add le_rfl
        (hcost.trans (mul_le_mul_of_nonneg_right (rate_mid k) (Nat.cast_nonneg _)))) le_rfl

private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    Branches root (TLG root f.cut cls) (Gen f k) (middle k) (gensOf P T w)
      (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h hpay _

omit hpay in
private theorem seed (s : Weak.Seed P Y.st) : Budget f root cls k (7*k) (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, _⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact residual
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st)
    (hw : Wide f (cwordEx P k e w) (wordT P T w).mass) :
    Budget f root cls (k+1) (7*k+6) (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h _) (gens P k h hpay _) hw

private theorem pass (hw : Lengths f P k T e) : Ledger f root cls (k+1) (7*k+6) (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact stamp (advance (h.ord i.1))
    · exact stamp (passWord P k h hpay w.1 (hw.ord (.inr w)))
  pend := by
    rintro ((q | i | w | w) | z)
    · exact stamp (advance (h.pend q))
    · exact stamp residual
    · exact stamp (passWord P k h hpay w.1
        (hw.pend (.inl (.inr (.inr (.inl w)))) (by intro _ h'; cases h')))
    · exact stamp (word (h.pend w.seed) (gens P k h hpay w.shells)
        (hw.pend (.inl (.inr (.inr (.inr w)))) (by intro _ h'; cases h')))
    · exact stamp (word residual (gens P k h hpay z.shells)
        (hw.pend (.inr z) (by intro _ h'; cases h')))
  atom := by
    rintro (a | i)
    · exact stamp (advance (h.atom a))
    · exact stamp (advance (pinch (h.ord i.1)))

end Pass

private theorem carry {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y)
    (h : Ledger f root cls b d T e) : Ledger f root cls b (d+1) (stepTrees g T) (e.step g) where
  ord := by
    rintro (i | q)
    · exact stamp (rotate (h.ord i))
    · exact stamp (rotate (h.pend q.1))
  pend q := stamp (rotate (h.pend q.1))
  atom := by
    rintro (a | τ)
    · exact stamp (promote (h.atom a.1))
    · exact stamp leaf

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q

private theorem run (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω)
    :
    ∀ k, Ledger f root cls k (7*k) (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0 => ⟨fun _ => stamp leaf, fun _ => stamp leaf, fun _ => stamp leaf⟩
  | k+1 => carry _ (pass _ k (run hγ hω k) (creation hγ hω f k) (lengths hγ hω f k))

theorem budget_root [QRPC.Adm Crec] (hγ : (F).InRange γ) {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    (hc : f.cut = QPBXTCLink.cutYO F γ (2/3) L ω j i t) :
    Bound f (7*j) (.offd ((texCAt F γ ω L j).ord i)) (rate j * grade F γ ω L j i) := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have ht := QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf
  rw [← hc] at ht
  have hh := (run (root := QPBXY.rootT F γ L ω j i)
    (cls := QPBXY.StopAt F γ (2/3) L ω j i) hγ hf.1 j).ord i [] rfl ht
  rw [(QUBxTreeRun.good_runTrees hl hf.1 L j).mord i] at hh
  exact hh.offd

end QAEncoder.Flat.Meter

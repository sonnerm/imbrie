import imbrie.QAEncoderFlatFund
import imbrie.QAEncoderOpaque
import imbrie.QAEncoderPrices
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree

/-! The packed opaque hulls have the same global budget.
Following the physical tree is essential at a crowd compression, where
the tree link forces a cut and the reset bounds the new leaf directly. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPBXTC QUBxTree

namespace QAEncoder.Flat.Mass
open QAEncoder.Opaque (Prices Extras prices extras prices_pass hull total)
variable {L : ℕ} {cut : QPBXM.Note L → Bool} {root : AT} {cls : List ℕ → Prop}

private def Budget (cut : QPBXM.Note L → Bool) (root : AT) (cls : List ℕ → Prop)
    (y : AT) (e : CEx L) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → TL root cut cls p e → fund cut e ≤ 219 * y.mass

private def Branches (cut : QPBXM.Note L → Bool) (root : AT)
    (rel : List ℕ → List (CEx L) → Prop) (y : AT) (es : List (CEx L)) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → rel p es → (es.map (fund cut)).sum ≤ 219 * y.mass

private structure Ledger (cut : QPBXM.Note L → Bool) (root : AT) (cls : List ℕ → Prop)
    {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, Budget cut root cls (T.ord i) (e.ord i)
  pend : ∀ i, Budget cut root cls (T.pend i) (e.pend i)
  atom : ∀ i, Budget cut root cls (T.atom i) (e.atom i)

private theorem stamp {y : AT} {e : CEx L} {m : QPBXM.Note L} (hv : hull (.note m e) ≤ 219 * y.mass)
    (h : Budget cut root cls y e) :
    Budget cut root cls y (.note m e) := by
  intro p hp ht
  cases ht with
  | noteCut hc _ => rw [fund, ite_eq_left hc]; exact hv
  | note hc he _ => rw [fund, ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]; exact max_le hv (h p hp he)

private theorem rotate {y : AT} {e : CEx L} {V : Op L} (h : Budget cut root cls y e) :
    Budget cut root cls y (.conj V e) := by
  intro p hp ht
  cases ht with | conj he => exact h p hp he

private theorem pinch {y : AT} {e : CEx L} (h : Budget cut root cls y e) :
    Budget cut root cls (.split true y) (.pinch e) := by
  intro p hp ht
  cases ht with | pinch _ he => exact h _ (QPBXTCSel.sub_child hp 0) he

private theorem offd {y : AT} {e : CEx L} (h : Budget cut root cls y e) :
    Budget cut root cls (.split false y) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd _ he => exact h _ (QPBXTCSel.sub_child hp 0) he
  | crowd hc _ => rw [hp] at hc; cases hc

private theorem leaf {y : AT} {m : QPBXM.Note L} {k} {V : Op L}
    (hv : hull (.note m (.leaf k V)) ≤ 219 * y.mass) :
    Budget cut root cls y (.note m (.leaf k V)) :=
  stamp hv (fun _ _ _ => hv)

private theorem res {y : AT} {lg e n sh D} (hv : hull (.res lg e n sh D) ≤ 219 * y.mass) :
    Budget cut root cls y (.res lg e n sh D) := fun _ _ _ => hv

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : Budget cut root cls ys s)
    (hg : Branches cut root (TLG root cut cls) gs (List.ofFn sh)) :
    Budget cut root cls (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht
  cases ht with | word _ hseed hgens =>
    have hh := hg _ (QPBXTCSel.sub_child hp 1) hgens
    rw [List.map_ofFn, List.sum_ofFn] at hh
    rw [fund, AT.mass, Nat.mul_add]
    exact Nat.add_le_add (hs _ (QPBXTCSel.sub_child hp 0) hseed) hh

private theorem crowd {ms k iv} {e : CEx L} (hv : hull e ≤ 219 * ms) :
    Budget cut root cls (.leaf .crowd ms k iv) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd hs _ => rw [hp] at hs; cases hs
  | crowd _ hc => rw [fund, fund, ite_eq_left hc]; exact hv

section Pass
variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ)
    (h : Ledger cut root cls T e) (hx : Extras P k e)

include h hx

private theorem principal (i : Y.st.ord.idx) :
    Budget cut root cls (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs with hc
  · exact crowd (hx.crowd i hc)
  · exact offd (h.ord i)

omit hx in
private theorem connList : ∀ l : List Y.st.aIdx,
    Branches cut root (TLC root cut cls) (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _ => Nat.zero_le _
  | a :: l, _, hp, ht => by
    cases ht with | cons _ he hrest =>
      have hh := h.atom a _ (QPBXTCSel.sub_child hp 0) he
      have hr := connList l _ (QPBXTCSel.sub_child hp 1) hrest
      simpa only [List.map_cons, List.sum_cons, Nat.mul_add, cChain, AT.mass] using
        Nat.add_le_add hh hr

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    Branches cut root (TLG root cut cls) (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _ => Nat.zero_le _
  | a :: l, _, hp, ht => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    cases ht with | cons _ hpr hcs hrest =>
      have hpr' := principal P k h hx a.1.1 _ (QPBXTCSel.sub_child hp 0) hpr
      have hc := connList h a.1.2.conns _ (QPBXTCSel.sub_child hp 1) (by
        rw [QPBXTCLink.ofFn_get_map] at hcs; exact hcs)
      have hr := genList l _ (QPBXTCSel.sub_child hp 2) hrest
      rw [← QPBXTCLink.ofFn_get_map a.1.2.conns e.atom, List.map_ofFn, List.sum_ofFn] at hc
      change ((fund cut (.offd (e.ord a.1.1)) +
        ∑ i : Fin a.1.2.conns.length, fund cut (e.atom (a.1.2.conns.get i))) +
        ((l.map (cshellEx P k e)).map (fund cut)).sum) ≤
        219 * (((prinT P T a.1.1).mass + (cChain (a.1.2.conns.map T.atom)).mass) +
          (QUBxTree.gChain (l.map (genOf P T))).mass)
      simp only [Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add hpr' hc) hr

private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    Branches cut root (TLG root cut cls) (gensOf P T w)
      (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h hx _

private theorem seed (s : Weak.Seed P Y.st) : Budget cut root cls (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, hv⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact res (hx.res i (WeakA.mem_short_sel P hv.1))
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st) :
    Budget cut root cls (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h hx _) (gens P k h hx _)

private theorem pass (hv : Prices (passTrees P T) (e.pass P k)) :
    Ledger cut root cls (passTrees P T) (e.pass P k) where
  ord := by
    intro x
    refine stamp (e := cexPassOrd P k e x) (m := QPBXM.ordNote (gpassZ P Y) x) (hv.ord x) ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact passWord P k h hx w.1
  pend := by
    intro x
    refine stamp (e := cexPassPend P k e x) (m := QPBXM.pendNote (gpassZ P Y) x) (hv.pend x) ?_
    rcases x with ((a | i | w | w) | z)
    · exact h.pend a
    · exact res (hx.res i.1 i.2)
    · exact passWord P k h hx w.1
    · exact word (h.pend w.seed) (gens P k h hx w.shells)
    · exact word (res (hx.res z.seed z.seed_sel)) (gens P k h hx z.shells)
  atom := by
    intro x
    refine stamp (e := cexPassAtom P e x) (m := QPBXM.atomNote (gpassZ P Y) x) (hv.atom x) ?_
    rcases x with a | i
    · exact h.atom a
    · exact pinch (h.ord i.1)

end Pass

private theorem step {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y)
    (h : Ledger cut root cls T e) (hv : Prices (stepTrees g T) (e.step g)) :
    Ledger cut root cls (stepTrees g T) (e.step g) where
  ord := by
    intro x
    refine stamp (e := cexStepOrd e g x) (m := QPBXM.ordNote g.out x) (hv.ord x) ?_
    rcases x with i | q
    · exact rotate (h.ord i)
    · exact rotate (h.pend q.1)
  pend q := stamp (hv.pend q) (rotate (h.pend q.1))
  atom := by
    rintro (a | t)
    · exact stamp (hv.atom (.inl a)) (h.atom a.1)
    · exact leaf (hv.atom (.inr t))

private theorem start (Y : GState L) (hv : Prices (startTrees Y) (CExP.start Y)) :
    Ledger cut root cls (startTrees Y) (CExP.start Y) :=
  ⟨fun i => leaf (hv.ord i), fun a => leaf (hv.pend a), fun a => leaf (hv.atom a)⟩

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q

private theorem run (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) :
    ∀ k, Ledger cut root cls (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0 => start _ (prices hγ hω L 0)
  | k+1 => step _ (pass _ k (run hγ hω k) (extras hγ hω L k) (prices_pass hγ hω L k))
      (prices hγ hω L (k+1))

theorem total_root [QRPC.Adm Crec] (hγ : (F).InRange γ) {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : CLEx L}
    (ha : a ∈ labelingsC (stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t)) :
    total (slim a) ≤ 219 * QPT2Cover.grade F γ ω L j i := by
  let cut := QPBXTCLink.cutYO F γ (2/3) L ω j i t
  have hl := QXFinal.legal_X P.densityBound hγ
  have ht := QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf
  have hn := (run (root := QPBXY.rootT F γ L ω j i) (cut := cut)
    (cls := QPBXY.StopAt F γ (2/3) L ω j i) hγ hf.1 j).ord i [] rfl ht
  rw [(QUBxTreeRun.good_runTrees hl hf.1 L j).mord i] at hn
  have hz (b : (QPT2Cover.St F γ ω L j).aIdx) : hull (.tex ((QPBXT.texAt F γ ω L j).atom b)) = 0 := by
    rw [← toT_texCAt]
    change hull ((texCAt F γ ω L j).atom b) = 0
    have hd : ((QPT2Cover.St F γ ω L j).atom b).op.IsDiag := (QPFacts.run_inv hl hf.1 L j).1.wf.j9.diag b
    rw [hull, QPBXTCWeightCore.csound_atom, Opaque.diagonal hd, QPBXEncFChk.hullLen_empty]
  apply (amount _ _ _ ha).trans
  simpa only [texShellAtC, rootC, fund, hz, sum_const_zero, Nat.add_zero] using hn

end QAEncoder.Flat.Mass

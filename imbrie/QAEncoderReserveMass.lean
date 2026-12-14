import imbrie.QAEncoderReserve
import imbrie.QAEncoderInitial
import imbrie.QPBXTermsC
import imbrie.QUBxTree

/-! # A single budget across all selected principal occurrences

The induction follows the physical record tree. In particular a crowd
principal with compressed mass is opaque at its own note. The maximum
in the recursion ranges over the principal branch only. Counting the
connector branches separately retains repeated occurrences.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW QPBXTC QUBxTree

namespace QAEncoder.Reserve
variable {L : ℕ} {U : Finset ℤ} {cut : QPBXM.Note L → Bool} {root : AT} {cls : List ℕ → Prop}

private def Budget (U : Finset ℤ) (cut : QPBXM.Note L → Bool) (root : AT) (cls : List ℕ → Prop)
    (y : AT) (e : CEx L) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → TL root cut cls p e → 19 * fund U cut e ≤ 10797 * y.mass

private def Branches (U : Finset ℤ) (cut : QPBXM.Note L → Bool) (root : AT)
    (rel : List ℕ → List (CEx L) → Prop) (y : AT) (es : List (CEx L)) : Prop :=
  ∀ p, QUY1Tree.sub root p = some y → rel p es → 19 * (es.map (fund U cut)).sum ≤ 10797 * y.mass

private structure Ledger (U : Finset ℤ) (cut : QPBXM.Note L → Bool) (root : AT) (cls : List ℕ → Prop)
    {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, Budget U cut root cls (T.ord i) (e.ord i)
  pend : ∀ i, Budget U cut root cls (T.pend i) (e.pend i)
  atom : ∀ i, Budget U cut root cls (T.atom i) (e.atom i)

private theorem stamp {y : AT} {e : CEx L} {m : QPBXM.Note L} (h : Budget U cut root cls y e) :
    Budget U cut root cls y (.note m e) := by
  intro p hp ht
  cases ht with
  | noteCut hc _ => simp [fund, hc]
  | note hc he _ => simpa only [fund, hc, Bool.false_eq_true, ite_false] using h p hp he

private theorem rotate {y : AT} {e : CEx L} {V : Op L} (h : Budget U cut root cls y e) :
    Budget U cut root cls y (.conj V e) := by
  intro p hp ht
  cases ht with | conj he => exact h p hp he

private theorem pinch {y : AT} {e : CEx L} (h : Budget U cut root cls y e) :
    Budget U cut root cls (.split true y) (.pinch e) := by
  intro p hp ht
  cases ht with | pinch _ he => exact h _ (QPBXTCSel.sub_child hp 0) he

private theorem offd {y : AT} {e : CEx L} (h : Budget U cut root cls y e) :
    Budget U cut root cls (.split false y) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd _ he => exact h _ (QPBXTCSel.sub_child hp 0) he
  | crowd hc _ => rw [hp] at hc; cases hc

private theorem leaf {y : AT} {k} {V : Op L} : Budget U cut root cls y (.leaf k V) :=
  fun _ _ _ => Nat.zero_le _

private theorem residual {y : AT} {lg e n sh D} : Budget U cut root cls y (.res lg e n sh D) :=
  fun _ _ _ => Nat.zero_le _

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : Budget U cut root cls ys s)
    (hg : Branches U cut root (TLG root cut cls) gs (List.ofFn sh)) :
    Budget U cut root cls (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht
  cases ht with | word _ hseed hgens =>
    have hh := hg _ (QPBXTCSel.sub_child hp 1) hgens
    rw [List.map_ofFn, List.sum_ofFn] at hh
    rw [fund, AT.mass, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (hs _ (QPBXTCSel.sub_child hp 0) hseed) hh

private theorem crowd {ms k iv} {e : CEx L} :
    Budget U cut root cls (.leaf .crowd ms k iv) (.offd e) := by
  intro p hp ht
  cases ht with
  | offd hs _ => rw [hp] at hs; cases hs
  | crowd _ hc => simp [fund, hc]

section Pass
variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ)
    (h : Ledger U cut root cls T e)

include h

private theorem principal (i : Y.st.ord.idx) :
    Budget U cut root cls (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact crowd
  · exact offd (h.ord i)

private theorem connList : ∀ l : List Y.st.aIdx,
    Branches U cut root (TLC root cut cls) (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _ => by simp
  | a :: l, _, hp, ht => by
    cases ht with | cons _ he hrest =>
      have hh := h.atom a _ (QPBXTCSel.sub_child hp 0) he
      have hr := connList l _ (QPBXTCSel.sub_child hp 1) hrest
      simpa only [List.map_cons, List.sum_cons, Nat.mul_add, cChain, AT.mass] using
        Nat.add_le_add hh hr

variable (hpay : ∀ a : Weak.AccIx P Y.st,
  19 * width U cut (cshellEx P k e a) ≤ 10797 * (prinT P T a.1.1).mass)

include hpay

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    Branches U cut root (TLG root cut cls) (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _ => by simp
  | a :: l, _, hp, ht => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    cases ht with | cons _ hpr hcs hrest =>
      have hpr' := principal P h a.1.1 _ (QPBXTCSel.sub_child hp 0) hpr
      have hc := connList h a.1.2.conns _ (QPBXTCSel.sub_child hp 1) (by
        rw [QPBXTCLink.ofFn_get_map] at hcs; exact hcs)
      have hr := genList l _ (QPBXTCSel.sub_child hp 2) hrest
      rw [← QPBXTCLink.ofFn_get_map a.1.2.conns e.atom, List.map_ofFn, List.sum_ofFn] at hc
      have hm : 19 * max (width U cut (cshellEx P k e a))
          (fund U cut (.offd (e.ord a.1.1))) ≤ 10797 * (prinT P T a.1.1).mass := by
        rw [mul_max_of_nonneg _ _ (Nat.zero_le 19)]
        exact max_le (hpay a) hpr'
      change 19 * ((max (width U cut (cshellEx P k e a))
        (fund U cut (.offd (e.ord a.1.1))) +
        ∑ i : Fin a.1.2.conns.length, fund U cut (e.atom (a.1.2.conns.get i))) +
        ((l.map (cshellEx P k e)).map (fund U cut)).sum) ≤
        10797 * (((prinT P T a.1.1).mass + (cChain (a.1.2.conns.map T.atom)).mass) +
          (QUBxTree.gChain (l.map (genOf P T))).mass)
      simp only [Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add hm hc) hr

private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    Branches U cut root (TLG root cut cls) (gensOf P T w)
      (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h hpay _

omit hpay in
private theorem seed (s : Weak.Seed P Y.st) : Budget U cut root cls (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, _⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact residual
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st) :
    Budget U cut root cls (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h _) (gens P k h hpay _)

private theorem pass : Ledger U cut root cls (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact stamp (h.ord i.1)
    · exact stamp (passWord P k h hpay w.1)
  pend := by
    rintro ((q | i | w | w) | z)
    · exact stamp (h.pend q)
    · exact stamp residual
    · exact stamp (passWord P k h hpay w.1)
    · exact stamp (word (h.pend w.seed) (gens P k h hpay w.shells))
    · exact stamp (word residual (gens P k h hpay z.shells))
  atom := by
    rintro (a | i)
    · exact stamp (h.atom a)
    · exact stamp (pinch (h.ord i.1))

end Pass

private theorem step {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y)
    (h : Ledger U cut root cls T e) : Ledger U cut root cls (stepTrees g T) (e.step g) where
  ord := by
    rintro (i | q)
    · exact stamp (rotate (h.ord i))
    · exact stamp (rotate (h.pend q.1))
  pend q := stamp (rotate (h.pend q.1))
  atom := by
    rintro (a | τ)
    · exact stamp (h.atom a.1)
    · exact stamp leaf

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q

private theorem run (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) :
    ∀ k, Ledger U cut root cls (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0 => ⟨fun _ => stamp leaf, fun _ => stamp leaf, fun _ => stamp leaf⟩
  | k+1 => by
    refine step _ (pass _ k (run hγ hω k) (fun a => ?_))
    have hh := QUBxTreeRun.mass_prinT ((F).Pr γ ω) (runTrees F γ ω L k)
      (QUBxTreeRun.good_runTrees («F» := F) (QXFinal.legal_X P.densityBound hγ) hω L k).mord a.1.1
    exact (accepted_width hγ hω U cut k a).trans (Nat.mul_le_mul_left _ hh.symm.le)

private theorem loc_sub : ∀ (a : QPBXT.LEx L), QPBXEncF.usubF a ⊆ U → QR3P.loc U a ⊆ U
  | .opq _, _ => inter_subset_left
  | .un _ _ _ _ a, h => by
    rw [QPBXEncF.usubF, union_subset_iff] at h
    exact union_subset h.1 (loc_sub a h.2)
  | .word _ _ _ _ a _ _ _ _ as, h => by
    simp only [QPBXEncF.usubF, union_subset_iff, Finset.biUnion_subset] at h
    refine union_subset (union_subset h.1.1 (loc_sub a h.1.2)) ?_
    exact biUnion_subset.mpr (fun i hi => union_subset (h.2 i hi).1 (loc_sub (as i) (h.2 i hi).2))

theorem total_root [QRPC.Adm Crec] (hγ : (F).InRange γ) {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : CLEx L}
    (ha : a ∈ labelingsC (stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t)) :
    19 * total (QPBXEncF.usubF a.toL) a ≤ 10797 * QPT2Cover.grade F γ ω L j i := by
  let U := QPBXEncF.usubF a.toL
  let cut := QPBXTCLink.cutYO F γ (2/3) L ω j i t
  have hl := QXFinal.legal_X P.densityBound hγ
  have ht := QPBXTCCresFin.treeLink_F3Og hγ L ω j i t hf
  have hn := (run (U := U) (root := QPBXY.rootT F γ L ω j i) (cut := cut)
    (cls := QPBXY.StopAt F γ (2/3) L ω j i) hγ hf.1 j).ord i [] rfl ht
  rw [(QUBxTreeRun.good_runTrees hl hf.1 L j).mord i] at hn
  have hw : width U cut (texShellAtC F γ ω L j i t) ≤ 549 * QPT2Cover.grade F γ ω L j i := by
    refine Finset.sup_le fun b hb => ?_
    have hu : QPBXEncF.usubF b.toL = U :=
      (QPCodex.tracked_eq_rootWindow hl hf.1 j i t cut (List.mem_toFinset.mp hb)).trans
        (QPCodex.tracked_eq_rootWindow hl hf.1 j i t cut ha).symm
    apply (Trace.hull_bound ((loc_sub b.toL hu.subset).trans
      (QPCodex.tracked_eq_rootWindow hl hf.1 j i t cut ha).subset)).trans
    exact_mod_cast QPLiveM.rootWinR_F3_549g hγ L ω j i t hf
  apply (Nat.mul_le_mul_left _ (total_le U cut _ _ ha)).trans
  have hw' : 19 * width U cut (texShellAtC F γ ω L j i t) ≤ 10797 * QPT2Cover.grade F γ ω L j i := by omega
  simpa only [texShellAtC, rootC, fund, sum_const_zero, Nat.add_zero, mul_max_of_nonneg _ _ (Nat.zero_le 19), max_le_iff] using
    And.intro hw' hn

end QAEncoder.Reserve

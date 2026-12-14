import imbrie.QPBXMEx
import imbrie.QPBXTCSel
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPCodexLiveWindowF3
import imbrie.QPLiveMRed
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUFinAudTC
import imbrie.QUY1Tree

/-! # A private root cell in the window of a nonterminal physical principal

The creation note of a surviving word identifies the mass of its tree.
At the creation of an inner shell, its selected principal has grade below
the capped root grade. Hence an uncut word of that principal is outside the
dense stop class. Its private leaf cell projects into the shell window. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW QPRun QPT2Cover
open QPBXM QPBXT QPBXTC QUBxTree QUY1Tree QPBXTCSel

namespace QPCodex

variable {L : ℕ}

/-- An ordinary or pending record with a visible shell exposes a word-creation
note at its own tree position. No descent into a colleague is required. -/
private def HasStamp (e : CEx L) := ∀ {root cut cls p}, TL root cut cls p e →
    nSh cut e ≠ 0 → ∃ m y, cut m = false ∧ sub root p = some y ∧
      QPBXY.atKey y = some (QPBXY.noteKey m)

private theorem stamp_note {e : CEx L} (m : Note L) (h : HasStamp e) :
    HasStamp (.note m e) := by
  intro root cut cls p ht hn
  cases ht with
  | noteCut hc _ => simp [nSh, hc] at hn
  | note hc he _ => exact h he (by simpa [nSh, hc] using hn)

private theorem stamp_word (m : Note L) {c s n sh} : HasStamp (.note m (.word c s n sh)) := by
  intro root cut cls p ht hn
  cases ht with
  | noteCut hc _ => simp [nSh, hc] at hn
  | note hc _ hk =>
    obtain ⟨y, hp, hy⟩ := hk trivial
    exact ⟨m, y, hc, hp, hy⟩

private theorem stamp_conj {e : CEx L} (U : Op L) (h : HasStamp e) :
    HasStamp (.conj U e) := by
  intro root cut cls p ht hn
  cases ht with | conj he => exact h he hn

private structure RecordStamps {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, HasStamp (e.ord i)
  pend : ∀ q, HasStamp (e.pend q)

private theorem stamp_pass {Y : GState L} {e : CExP Y} (P : Params) (k : ℕ)
    (h : RecordStamps e) : RecordStamps (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact stamp_note _ (h.ord i.1)
    · exact stamp_word _
  pend := by
    rintro ((q | i | w | w) | z)
    · exact stamp_note _ (h.pend q)
    · exact stamp_note _ (fun _ hn => (hn rfl).elim)
    · exact stamp_word _
    · exact stamp_word _
    · exact stamp_word _

private theorem stamp_step {Z : GState L} {e : CExP Z} (g : GData Z) (h : RecordStamps e) :
    RecordStamps (e.step g) where
  ord := by
    rintro (i | q)
    · exact stamp_note _ (stamp_conj _ (h.ord i))
    · exact stamp_note _ (stamp_conj _ (h.pend q.1))
  pend q := stamp_note _ (stamp_conj _ (h.pend q.1))

private theorem run_stamps (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ k, RecordStamps (texCAt F γ ω L k)
  | 0 => ⟨fun _ => stamp_note _ (fun _ hn => (hn rfl).elim),
          fun _ => stamp_note _ (fun _ hn => (hn rfl).elim)⟩
  | k + 1 => stamp_step _ (stamp_pass _ k (run_stamps F γ ω L k))

/-- A position outside the dense stop class has a cell carried by just one
leaf of the full tree. -/
theorem privateCell_of_noStop {root : AT} {ρ : ℕ → ℕ} {a : ℕ} {p : List ℕ}
    (hn : ¬ QUY1Sharp.StopClass23 root ρ a (2/3) p) :
    ∃ u ∈ (below root p).biUnion (leafCells root ρ),
      u ∉ QUY1Frontier.rep (lpos root) (leafCells root ρ) := by
  have hd : ¬ QUY1Frontier.Dense (lpos root) (leafCells root ρ)
      (fun l => a * leafMass root l) (2/3) (below root p) := fun h => hn (.inr (.inr h))
  by_contra! h
  have he : (below root p).biUnion (leafCells root ρ) \
      QUY1Frontier.rep (lpos root) (leafCells root ρ) = ∅ := sdiff_eq_empty_iff_subset.mpr h
  apply hd
  unfold QUY1Frontier.Dense QUY1Frontier.plen
  rw [he, card_empty, Nat.cast_zero, sub_zero]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

private theorem offd_of_nonterminal {root : AT} {cut : Note L → Bool} {cls p} {e : CEx L}
    (ht : TL root cut cls p (.offd e)) (hn : nSh cut e ≠ 0) :
    ∃ z, sub root p = some (.split false z) ∧ TL root cut cls (p ++ [0]) e := by
  cases ht with
  | offd hs htl => exact ⟨_, hs, htl⟩
  | crowd _ hc => exact (hn (by simp [nSh, hc])).elim

/-- A live principal at its physical creation step supplies a non-repeated
cell inside its shell window in the capped root partition. The two tree
premises identify that principal occurrence in the root. -/
theorem privateCell_of_acceptedPrincipal_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} {k j : ℕ} (hkj : k < j)
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (a : Weak.AccIx ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L k)) {p : List ℕ}
    (hp : sub (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) p =
      some (prinT ((QXFinal3.F3 P q).Pr γ ω) (runTrees (QXFinal3.F3 P q) γ ω L k) a.1.1))
    (ht : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)
      (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2/3) L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ (2/3) L ω j i) p
      (.offd ((texCAt (QXFinal3.F3 P q) γ ω L k).ord a.1.1)))
    (hn : nSh (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2/3) L ω j i t)
      ((texCAt (QXFinal3.F3 P q) γ ω L k).ord a.1.1) ≠ 0) :
    ∃ u ∈ windowCells (St (QXFinal3.F3 P q) γ ω L j)
        (sinfo ((QXFinal3.F3 P q).Pr γ ω) k ((QXFinal3.F3 P q).runAt γ ω L k).1 a.1.1 a.1.2).S,
      u ∉ QUY1Frontier.rep (lpos (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i))
        (leafCells (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (rootCell (St (QXFinal3.F3 P q) γ ω L j))) := by
  let F := QXFinal3.F3 P q
  let X := St F γ ω L j
  let y := (runTrees F γ ω L k).ord a.1.1
  let root := QPBXY.rootT F γ L ω j i
  let cut := QPBXTCLink.cutYO F γ (2/3) L ω j i t
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hgrade := QUFinAudTC.grade_sel_lt_root_F3 hf hkj (QUBxTreeRun.accIx_sel _ a)
  have hy : y.mass = ((St F γ ω L k).ord.entry a.1.1).grade :=
    (QUBxTreeRun.good_runTrees hleg hf.1 L k).mord a.1.1
  obtain ⟨hz, htl⟩ : sub root (p ++ [0]) = some y ∧
      TL root cut (QPBXY.StopAt F γ (2/3) L ω j i) (p ++ [0]) ((texCAt F γ ω L k).ord a.1.1) := by
    obtain ⟨z, hs, htl⟩ := offd_of_nonterminal ht hn
    have hsplit : prinT (F.Pr γ ω) (runTrees F γ ω L k) a.1.1 = .split false z :=
      Option.some.inj (hp.symm.trans hs)
    unfold prinT at hsplit
    split_ifs at hsplit with hc
    cases hsplit
    exact ⟨QPBXTCSel.sub_child hs 0, htl⟩
  obtain ⟨m, z, hcut, hz', hkey⟩ := (run_stamps F γ ω L k).ord a.1.1 htl hn
  have hzy : z = y := Option.some.inj (hz'.symm.trans hz)
  subst z
  have hm : y.mass = m.grade := (QPBXTCLink.atKey_mass hkey).symm
  have hnstop : ¬ QPBXY.StopAt F γ (2/3) L ω j i (p ++ [0]) := by
    intro hs
    have hc : QPBXTCLink.StopNoteO F γ (2/3) L ω j i m :=
      Or.inl ⟨by rw [← hm, hy]; exact hgrade, p ++ [0], y, hz, hkey, hs⟩
    exact Bool.false_ne_true (hcut.symm.trans (decide_eq_true hc))
  obtain ⟨u, hu, hpriv⟩ := privateCell_of_noStop hnstop
  rw [QPBXTCCover.below_cells root _ y hz] at hu
  obtain ⟨z, hzsite, rfl⟩ := mem_image.mp hu
  have hs := (QPBXTCCover.nGood_runTrees hleg hf.1 L k).ord a.1.1
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (hs.1 hzsite)
  exact ⟨_, mem_image.mpr ⟨x, QPBXEncFNest.phys_sub_winS _ _ _ _ hx, rfl⟩, hpriv⟩

section Live

open QPLiveM

/-- A fixed root tree and a property of the window charged by each list entry. -/
private structure WindowTest (L : ℕ) where
  root : AT
  cut : Note L → Bool
  cls : List ℕ → Prop
  ok : Finset (Fin L) → Prop

namespace WindowTest

private def allEntries (v : WindowTest L) (e : CEx L) : Prop :=
  ∀ fr b x, x ∈ liveList v.cut fr b e → v.ok x.1

private def record (v : WindowTest L) (y : AT) (e : CEx L) : Prop :=
  ∀ p, sub v.root p = some y → TL v.root v.cut v.cls p e → v.allEntries e

private def gensOK (v : WindowTest L) (y : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub v.root p = some y → TLG v.root v.cut v.cls p es → ∀ e ∈ es, v.allEntries e

private def connsOK (v : WindowTest L) (y : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub v.root p = some y → TLC v.root v.cut v.cls p es → ∀ e ∈ es, v.allEntries e

private structure Ledger (v : WindowTest L) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, v.record (T.ord i) (e.ord i)
  pend : ∀ i, v.record (T.pend i) (e.pend i)
  atom : ∀ a, v.record (T.atom a) (e.atom a)

variable {v : WindowTest L}

private theorem note {y : AT} {e : CEx L} {m : Note L} (h : v.record y e) :
    v.record y (.note m e) := by
  intro p hp ht fr b x hx
  cases ht with
  | noteCut hc _ => simp [liveList, hc] at hx
  | note hc ht _ => exact h p hp ht fr b x (by simpa [liveList, hc] using hx)

private theorem conj {y : AT} {e : CEx L} {U : Op L} (h : v.record y e) :
    v.record y (.conj U e) := by
  intro p hp ht
  cases ht with | conj ht => exact h p hp ht

private theorem pinch {y : AT} {e : CEx L} (h : v.record y e) :
    v.record (.split true y) (.pinch e) := by
  intro p hp ht
  cases ht with | pinch _ ht => exact h _ (sub_child hp 0) ht

private theorem offd {y : AT} {e : CEx L} (h : v.record y e) :
    v.record (.split false y) (.offd e) := by
  intro p hp ht fr b x hx
  cases ht with
  | offd _ ht => exact h _ (sub_child hp 0) ht fr b x hx
  | crowd _ hc => simp [liveList, hc] at hx

private theorem opaqueLeaf {y : AT} {k} {U : Op L} : v.record y (.leaf k U) := by
  intro _ _ _ fr b x hx
  simp [liveList] at hx

private theorem residual {y : AT} {lg e n sh D} : v.record y (.res lg e n sh D) := by
  intro _ _ _ fr b x hx
  simp [liveList] at hx

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : v.record ys s) (hg : v.gensOK gs (List.ofFn sh)) :
    v.record (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht fr b x hx
  cases ht with | word _ hseed hgens =>
    simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
    rcases hx with hx | ⟨_, ⟨k, rfl⟩, hx⟩
    · exact hs _ (sub_child hp 0) hseed fr b x hx
    · exact hg _ (sub_child hp 1) hgens _ (List.mem_ofFn.mpr ⟨k, rfl⟩) fr b x hx

section Pass
variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ)
  (h : v.Ledger T e)

include h

private theorem principal (i : Y.st.ord.idx) :
    v.record (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · intro p hp ht fr b x hx
    generalize he : e.ord i = E at ht hx
    cases ht with
    | offd hs _ => rw [hp] at hs; cases hs
    | crowd _ hc => simp [liveList, hc] at hx
  · exact offd (h.ord i)

private theorem connList : ∀ l : List Y.st.aIdx,
    v.connsOK (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _, _, he => by cases he
  | a :: l, p, hp, ht, E, he => by
    cases ht with | cons _ ha htl =>
      rcases List.mem_cons.mp he with rfl | he
      · exact h.atom a _ (sub_child hp 0) ha
      · exact connList l _ (sub_child hp 1) htl E he

/-- Check the charge at creation, with the principal at its actual position. -/
private def accepts (v : WindowTest L) (P : Params) (k : ℕ) {Y : GState L}
    (T : Trees Y) (e : CExP Y) : Prop :=
  ∀ (a : Weak.AccIx P Y.st) p, sub v.root p = some (prinT P T a.1.1) →
    TL v.root v.cut v.cls p (.offd (e.ord a.1.1)) → nSh v.cut (e.ord a.1.1) ≠ 0 →
    v.ok (sinfo P k Y a.1.1 a.1.2).S

variable (ha : v.accepts P k T e)

include ha

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    v.gensOK (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _, _, he => by cases he
  | a :: l, p, hp, ht, E, he => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun z => e.atom (a.1.2.conns.get z)) :: l.map (cshellEx P k e)) at ht
    cases ht with | cons _ hpr hcs hrest =>
      rcases List.mem_cons.mp he with rfl | he
      · intro fr b x hx
        change x ∈ liveList v.cut fr b (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
          (fun z => e.atom (a.1.2.conns.get z))) at hx
        simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
        rcases hx with (hx | hx) | ⟨_, ⟨z, rfl⟩, hx⟩
        · split_ifs at hx with notLive
          · cases hx
          · obtain rfl := List.mem_singleton.mp hx
            apply ha a _ (sub_child hp 0) hpr
            intro hz
            exact notLive (by simp [nSh, hz])
        · exact principal P h _ _ (sub_child hp 0) hpr _ _ x hx
        · rw [QPBXTCLink.ofFn_get_map] at hcs
          exact connList h _ _ (sub_child hp 1) hcs _
            (List.mem_map_of_mem (f := e.atom) (List.get_mem _ z)) _ _ x hx
      · exact genList l _ (sub_child hp 2) hrest E he
private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    v.gensOK (gensOf P T w) (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h ha _

omit ha in
private theorem seed (s : Weak.Seed P Y.st) : v.record (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, _⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact residual
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st) : v.record (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h _) (gens P k h ha _)

private theorem pass : v.Ledger (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact note (h.ord i.1)
    · exact note (passWord P k h ha w.1)
  pend := by
    rintro ((q | i | w | w) | z)
    · exact note (h.pend q)
    · exact note residual
    · exact note (passWord P k h ha w.1)
    · exact note (word (h.pend w.seed) (gens P k h ha w.shells))
    · exact note (word residual (gens P k h ha z.shells))
  atom := by
    rintro (a | i)
    · exact note (h.atom a)
    · exact note (pinch (h.ord i.1))

end Pass

private theorem step {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y) (h : v.Ledger T e) :
    v.Ledger (stepTrees g T) (e.step g) where
  ord := by
    rintro (i | q)
    · exact note (conj (h.ord i))
    · exact note (conj (h.pend q.1))
  pend q := note (conj (h.pend q.1))
  atom := by
    rintro (a | τ)
    · exact note (h.atom a.1)
    · exact note opaqueLeaf

private theorem start (Y : GState L) : v.Ledger (startTrees Y) (CExP.start Y) :=
  ⟨fun _ => note opaqueLeaf, fun _ => note opaqueLeaf, fun _ => note opaqueLeaf⟩

private theorem run (F : RuleFam) (γ : ℝ) (ω : Disorder) (j : ℕ)
    (ha : ∀ k < j, v.accepts (F.Pr γ ω) k (runTrees F γ ω L k) (texCAt F γ ω L k)) :
    ∀ k ≤ j, v.Ledger (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0, _ => start _
  | k + 1, hk => step _ (pass _ k (run F γ ω j ha k (Nat.le_of_succ_le hk)) (ha k hk))

end WindowTest

/-- Every entry of the current physical live list has a private root cell.
The current list includes a shell only if its principal contains an exposed
shell. This hypothesis is used in the proof at the creation step. -/
theorem liveEntry_privateCell_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {x : Ent L}
    (hx : x ∈ lstAt (QPBXTCLink.YRuleF3CO γ) L ω j i t) :
    ∃ u ∈ windowCells (St (QXFinal3.F3 P q) γ ω L j) x.1,
      u ∉ QUY1Frontier.rep (lpos (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i))
        (leafCells (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)
          (rootCell (St (QXFinal3.F3 P q) γ ω L j))) := by
  let F := QXFinal3.F3 P q
  let X := St F γ ω L j
  let root := QPBXY.rootT F γ L ω j i
  let v : WindowTest L := ⟨root, QPBXTCLink.cutYO F γ (2/3) L ω j i t,
    QPBXY.StopAt F γ (2/3) L ω j i, fun W => ∃ u ∈ windowCells X W,
      u ∉ QUY1Frontier.rep (lpos root) (leafCells root (rootCell X))⟩
  have ha (k : ℕ) (hk : k < j) : v.accepts (F.Pr γ ω) k (runTrees F γ ω L k) (texCAt F γ ω L k) :=
    fun a _ hp ht hn => privateCell_of_acceptedPrincipal_F3 hγ hk i t hf a hp ht hn
  have hr := (WindowTest.run F γ ω j ha j le_rfl).ord i [] rfl
    (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf)
  unfold lstAt texShellAtC rootC at hx
  simp only [liveList, Bool.true_or, ite_true, List.nil_append, List.mem_append, List.mem_flatten,
    List.mem_ofFn] at hx
  rcases hx with hx | ⟨_, ⟨_, rfl⟩, hx⟩
  · exact hr false j x hx
  · simp at hx

end Live
end QPCodex

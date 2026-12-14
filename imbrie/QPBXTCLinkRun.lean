import imbrie.QPBXTCLinkCore
import imbrie.QPBXMEx
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree

/-! # QPBXTCLinkRun · the tree match along the run (package C5 TREE-LINK, Y8)

Round QA (2026-12-08), package **C5 TREE-LINK**; log `QP_TCLINK_log.md`.

**Theorem (`linv_run`, `tm_root`).** At every state of the rule's (ZN) run, the connector-exposing
expression of every ordinary record, pending record and atom (`QPBXTC.texCW`) matches its actual
tree (`QUBxTree.runTreesW`) in the sense of `QPBXTCLink.TM`: same pattern (pass and step), every
stamp `m` over a tree `y` has `y.mass = m.grade`, `lsites y ⊆ natSites m.ext` and crowd leaves of `y`
at clocks `≤ m.k` (`< m.k` unless `m` is the creation stamp of the word `y`), every creation stamp
carries the AT key of its word (**the key link**: `gpassZ` keeps the clock and the partition, the new
book is `wBook`, `q`-words, (ZN) words and `R`-words are booked on their extent, mass = grade), and a crowded
colleague's principal `offd (ordNote g ⋯)` sits at its crowd leaf with that note's clock and sites.

Inputs (run invariants of Dan's audited files): masses are grades (`QUBxTreeRun.Good`), leaf sites
lie in the booking / base (`QPBXTCCover.NGood`), for the trees of every state and of every pass. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXTC QUBxTree

namespace QPBXTCLink

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- Masses are grades (the mass fields of `QUBxTreeRun.Good`). -/
structure MassOK {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade
  pend : ∀ q, (T.pend q).mass = (Y.st.pend.entry q).grade
  atom : ∀ a, (T.atom a).mass = (Y.st.atom a).grade

theorem MassOK.of_good {g : ℕ → ℕ} {b : ℕ} {Y : GState L} {T : Trees Y} (h : QUBxTreeRun.Good g b T) :
    MassOK T := ⟨h.mord, h.mpend, h.matom⟩

/-- Every crowd leaf of every tree has clock `< b`. -/
structure CBT (b : ℕ) {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, CB b (T.ord i)
  pend : ∀ q, CB b (T.pend q)
  atom : ∀ a, CB b (T.atom a)

/-- A stamped expression. -/
def IsNote : CEx L → Prop
  | .note .. => True
  | _ => False

theorem not_word_of_note {e : CEx L} (h : IsNote e) : ¬ IsWordC e := by
  cases e <;> simp_all [IsNote, IsWordC]

/-- **The tree match of a ledger.** -/
structure LInv {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TM (T.ord i) (e.ord i)
  pend : ∀ q, TM (T.pend q) (e.pend q)
  atom : ∀ a, TM (T.atom a) (e.atom a)

/-- Every expression of the ledger is stamped. -/
structure Stamped {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, IsNote (e.ord i)
  pend : ∀ q, IsNote (e.pend q)
  atom : ∀ a, IsNote (e.atom a)

theorem natSites_phys (X : State L) (B : Finset (Fin X.part.n)) :
    QPBXY.natSites (X.part.phys B) = sitesN X B := by
  ext x
  simp only [QPBXY.natSites, Finset.pure_def, Finset.bind_def, Finset.sup_singleton_apply,
    Finset.image_id', Finset.mem_image, sitesN]

/-- The note facts of a stamp booked on `B` in `X`. -/
theorem ni_of {z : AT} {m : Note L} (X : State L) (B : Finset (Fin X.part.n))
    (hext : m.ext = X.part.phys B) (hm : z.mass = m.grade) (hs : QUTreeCover.lsites z ⊆ sitesN X B)
    (hc : CB (m.k + 1) z) : NI z m :=
  ⟨hm, by rw [hext, natSites_phys]; exact hs, hc⟩

/-- **The key link** at a word: clock, mass = grade, extent sites. -/
theorem key_word {c : ℕ} {sk : SK} {iv : Finset ℕ} {x : ℕ} {s g : AT} {m : Note L}
    (hk : m.k = c) (hm : (AT.word c sk iv x s g).mass = m.grade) (hs : QPBXY.natSites m.ext = iv) :
    QPBXY.atKey (.word c sk iv x s g) = some (QPBXY.noteKey m) := by
  unfold QPBXY.atKey QPBXY.noteKey
  rw [hk, ← hm, hs]
  rfl

/-! ## 2. Lists -/

theorem ofFn_get_map {α β : Type*} (l : List α) (f : α → β) :
    List.ofFn (fun k : Fin l.length => f (l.get k)) = l.map f := by
  apply List.ext_getElem <;> simp

theorem tmc_map {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TM (f a) (g a)) :
    ∀ l : List α, TMC (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (tmc_map f g h l)

theorem tmg_map {α : Type*} (f : α → Gen) (g : α → CEx L)
    (h : ∀ a, ∃ (σ : QPBXT.SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (prin : CEx L) (n : ℕ)
      (nums : Fin n → NumD L) (cs : Fin n → CEx L),
      g a = .shell σ c κ0 prin n nums cs ∧ TM (f a).pr prin ∧ TMC (f a).cs (List.ofFn cs)) :
    ∀ l : List α, TMG (gChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => by
    obtain ⟨σ, c, κ0, prin, n, nums, cs, he, h1, h2⟩ := h a
    show TMG (.gcons _ _ _ _ _ _) (g a :: l.map g)
    rw [he]
    exact .cons h1 h2 (tmg_map f g h l)

/-! ## 3. The weak pass -/

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)

/-- The principal part of a shell matches. -/
theorem tm_prin (hL : LInv T e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (i : Y.st.ord.idx) : TM (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · obtain ⟨b, hb⟩ := hon i
    rw [hb]
    have h := TM.crowd (m := ordNote Y i) (e := b) (ms := Weak.reset P Y.st i) rfl
    rw [show QPBXY.natSites (ordNote Y i).sites = sitesN Y.st (Y.st.ord.entry i).book from
      natSites_phys _ _] at h
    exact h
  · exact .offd (hL.ord i)

/-- The colleagues of a word match. -/
theorem tm_gens (hL : LInv T e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) {m : ℕ}
    (w : Fin m → Weak.AccIx P Y.st) :
    TMG (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  refine tmg_map _ _ (fun a => ?_) _
  refine ⟨_, _, _, _, _, _, _, rfl, tm_prin P T e hL hon a.1.1, ?_⟩
  show TMC (cChain (a.1.2.conns.map T.atom))
    (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
  rw [ofFn_get_map a.1.2.conns e.atom]
  exact tmc_map _ _ hL.atom _

/-- The seed of a PX word matches. -/
theorem tm_seed (hL : LInv T e) (s : Weak.Seed P Y.st) : TM (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hL.ord i
  · exact .pinch (hL.ord i)
  · exact .offd (hL.ord i)
  · exact .res
  · exact hL.ord i

/-- A PX word matches. -/
theorem tm_word (hL : LInv T e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (w : Weak.Word P Y.st) : TM (wordT P T w) (cwordEx P j e w) :=
  .word (tm_seed P j T e hL w.2.1.1) (tm_gens P j T e hL hon w.2.1.2)

/-- The crowd leaves of the new nodes have clock `≤ k` (old trees: `< k`). -/
theorem cb_prin (hc : CBT Y.st.k T) (i : Y.st.ord.idx) : CB (Y.st.k + 1) (prinT P T i) := by
  unfold prinT
  split_ifs
  · intro _; exact Nat.lt_succ_self _
  · exact CB.mono (Nat.le_succ _) _ (hc.ord i)

theorem cb_cChain {b : ℕ} : ∀ l : List AT, (∀ y ∈ l, CB b y) → CB b (cChain l)
  | [], _ => trivial
  | y :: l, h => ⟨h y (by simp), cb_cChain l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem cb_gChain {b : ℕ} : ∀ l : List Gen, (∀ g ∈ l, CB b g.pr ∧ CB b g.cs) → CB b (gChain l)
  | [], _ => trivial
  | g :: l, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      cb_gChain l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem cb_gens (hc : CBT Y.st.k T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    CB (Y.st.k + 1) (gensOf P T w) := by
  apply cb_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  refine ⟨cb_prin P T hc a.1.1, cb_cChain _ fun y hy => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  exact CB.mono (Nat.le_succ _) _ (hc.atom b)

theorem cb_seed (hc : CBT Y.st.k T) (s : Weak.Seed P Y.st) : CB (Y.st.k + 1) (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact CB.mono (Nat.le_succ _) _ (hc.ord i)
  · exact CB.mono (Nat.le_succ _) _ (hc.ord i)
  · exact CB.mono (Nat.le_succ _) _ (hc.ord i)
  · intro h; cases h
  · exact CB.mono (Nat.le_succ _) _ (hc.ord i)

theorem cb_word (hc : CBT Y.st.k T) (w : Weak.Word P Y.st) : CB (Y.st.k + 1) (wordT P T w) :=
  ⟨cb_seed P T hc w.2.1.1, cb_gens P T hc w.2.1.2⟩

/-- **The crowd clock bound after the pass**: `≤ k`. -/
theorem cbt_pass (hc : CBT Y.st.k T) : CBT (Y.st.k + 1) (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact CB.mono (Nat.le_succ _) _ (hc.ord i.1)
    · exact cb_word P T hc w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact CB.mono (Nat.le_succ _) _ (hc.pend q)
    · intro h; cases h
    · exact cb_word P T hc w.1
    · exact ⟨CB.mono (Nat.le_succ _) _ (hc.pend w.seed), cb_gens P T hc w.shells⟩
    · exact ⟨(fun h => by cases h), cb_gens P T hc z.shells⟩
  atom := by
    rintro (a | i)
    · exact CB.mono (Nat.le_succ _) _ (hc.atom a)
    · exact CB.mono (Nat.le_succ _) _ (hc.ord i.1)

/-- **The tree match through the weak pass.** -/
theorem linv_pass (hL : LInv T e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (hst : Stamped e) (hc : CBT Y.st.k T) (hM : MassOK (passTrees P T))
    (hN : QPBXTCCover.NGood (passTrees P T)) : LInv (passTrees P T) (e.pass P j) where
  ord := by
    have hc' := cbt_pass P T hc
    intro x
    refine .note (ni_of _ _ rfl (hM.ord x) (hN.ord x).1 (hc'.ord x)) ?_ ?_ ?_
    · rcases x with i | w
      · exact hL.ord i.1
      · exact tm_word P j T e hL hon w.1
    · have hm := hM.ord x
      rcases x with i | w
      · intro hw; exact absurd hw (not_word_of_note (hst.ord i.1))
      · intro _
        exact key_word rfl hm (natSites_phys _ _)
    · rcases x with i | w
      · intro _; exact hc.ord i.1
      · intro hw; exact absurd trivial hw
  pend := by
    have hc' := cbt_pass P T hc
    intro x
    refine .note (ni_of _ _ rfl (hM.pend x) (hN.pend x).1 (hc'.pend x)) ?_ ?_ ?_
    · rcases x with ((q | i | w | w) | z)
      · exact hL.pend q
      · exact .res
      · exact tm_word P j T e hL hon w.1
      · exact .word (hL.pend w.seed) (tm_gens P j T e hL hon w.shells)
      · exact .word .res (tm_gens P j T e hL hon z.shells)
    · have hm := hM.pend x
      rcases x with ((q | i | w | w) | z)
      · intro hw; exact absurd hw (not_word_of_note (hst.pend q))
      · intro hw; exact hw.elim
      · intro _
        exact key_word rfl hm (natSites_phys _ _)
      · intro _
        exact key_word rfl hm (natSites_phys _ _)
      · intro _
        exact key_word rfl hm (natSites_phys _ _)
    · rcases x with ((q | i | w | w) | z)
      · intro _; exact hc.pend q
      · intro _ h; cases h
      · intro hw; exact absurd trivial hw
      · intro hw; exact absurd trivial hw
      · intro hw; exact absurd trivial hw
  atom := by
    have hc' := cbt_pass P T hc
    intro x
    refine .note (ni_of _ _ rfl (hM.atom x) (hN.atom x).1 (hc'.atom x)) ?_ ?_ ?_
    · rcases x with a | i
      · exact hL.atom a
      · exact .pinch (hL.ord i.1)
    · rcases x with a | i
      · intro hw; exact absurd hw (not_word_of_note (hst.atom a))
      · intro hw; exact hw.elim
    · rcases x with a | i
      · intro _; exact hc.atom a
      · intro _; exact hc.ord i.1

theorem stamped_pass : Stamped (e.pass P j) := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

end Pass

/-! ## 4. The gated step -/

section Step
variable {Z : GState L} (g : GData Z) (T : Trees Z) (e : CExP Z)

theorem cbt_step {b : ℕ} (hc : CBT b T) : CBT b (stepTrees g T) where
  ord := by
    rintro (i | q)
    · exact hc.ord i
    · exact hc.pend q.1
  pend q := hc.pend q.1
  atom := by
    rintro (a | τ)
    · exact hc.atom a.1
    · intro h; cases h

/-- **The tree match through a gated step.** -/
theorem linv_step (hL : LInv T e) (hst : Stamped e) (hc : CBT (Z.st.k + 1) T)
    (hM : MassOK (stepTrees g T)) (hN : QPBXTCCover.NGood (stepTrees g T)) :
    LInv (stepTrees g T) (e.step g) where
  ord := by
    have hc' := cbt_step g T hc
    intro x
    refine .note (ni_of _ _ rfl (hM.ord x) (hN.ord x).1 (CB.mono (Nat.le_succ _) _ (hc'.ord x))) ?_
      (fun hw => absurd hw (by rcases x with i | q <;> exact id)) (fun _ => hc'.ord x)
    rcases x with i | q
    · exact .conj (hL.ord i)
    · exact .conj (hL.pend q.1)
  pend := by
    have hc' := cbt_step g T hc
    intro q
    exact .note (ni_of _ _ rfl (hM.pend q) (hN.pend q).1 (CB.mono (Nat.le_succ _) _ (hc'.pend q)))
      (.conj (hL.pend q.1)) (fun hw => hw.elim) (fun _ => hc'.pend q)
  atom := by
    have hc' := cbt_step g T hc
    intro x
    refine .note (ni_of _ _ rfl (hM.atom x) (hN.atom x).1 (CB.mono (Nat.le_succ _) _ (hc'.atom x)))
      ?_ ?_
      (fun _ => hc'.atom x)
    · rcases x with a | τ
      · exact hL.atom a.1
      · exact .table
    · rcases x with a | τ
      · intro hw; exact absurd hw (not_word_of_note (hst.atom a.1))
      · intro hw; exact hw.elim

end Step

/-! ## 5. The start and the run -/

theorem linv_start (Y0 : GState L) : LInv (startTrees Y0) (CExP.start Y0) where
  ord i := .note (ni_of _ _ rfl rfl (fun _ hx => hx) (fun h => by cases h)) .start
    (fun hw => hw.elim) (fun _ h => by cases h)
  pend q := .note (ni_of _ _ rfl rfl (fun _ hx => hx) (fun h => by cases h)) .start
    (fun hw => hw.elim) (fun _ h => by cases h)
  atom a := .note (ni_of _ _ rfl rfl (fun _ hx => hx) (fun h => by cases h)) .start
    (fun hw => hw.elim) (fun _ h => by cases h)

theorem cbt_start (Y0 : GState L) (b : ℕ) : CBT b (startTrees Y0) where
  ord _ := show LK.start = LK.crowd → _ from fun h => by cases h
  pend _ := show LK.start = LK.crowd → _ from fun h => by cases h
  atom _ := show LK.start = LK.crowd → _ from fun h => by cases h

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

theorem onote_run : ∀ (j : ℕ) (i : (runStW P par D gate Y0 R0 j).1.st.ord.idx),
    ∃ b, (texCW P par D gate Y0 R0 j).ord i = .note (ordNote (runStW P par D gate Y0 R0 j).1 i) b
  | 0, _ => ⟨_, rfl⟩
  | _ + 1, _ => ⟨_, rfl⟩

theorem stamped_run : ∀ j : ℕ, Stamped (texCW P par D gate Y0 R0 j)
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | _ + 1 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

/-- **The tree match along the run**, from the mass and leaf-site invariants of the trees of every
state and of every pass. -/
theorem linv_run
    (hMs : ∀ j, MassOK (runTreesW P par D gate Y0 R0 j))
    (hNs : ∀ j, QPBXTCCover.NGood (runTreesW P par D gate Y0 R0 j))
    (hMp : ∀ j, MassOK (passTrees P (runTreesW P par D gate Y0 R0 j)))
    (hNp : ∀ j, QPBXTCCover.NGood (passTrees P (runTreesW P par D gate Y0 R0 j))) :
    ∀ j, LInv (runTreesW P par D gate Y0 R0 j) (texCW P par D gate Y0 R0 j) ∧
      CBT (runStW P par D gate Y0 R0 j).1.st.k (runTreesW P par D gate Y0 R0 j)
  | 0 => ⟨linv_start Y0, cbt_start Y0 _⟩
  | j + 1 => by
    obtain ⟨hL, hc⟩ := linv_run hMs hNs hMp hNp j
    have hLp := linv_pass P j _ _ hL (onote_run P par D gate Y0 R0 j) (stamped_run P par D gate Y0 R0 j)
      hc (hMp j) (hNp j)
    have hcp := cbt_pass P _ hc
    refine ⟨linv_step _ _ _ hLp (stamped_pass P j _) hcp (hMs (j + 1)) (hNs (j + 1)),
      cbt_step _ _ hcp⟩

end Run

/-! ## 6. The canonical run -/

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The tree match of every record of the canonical run** (unit box, legal run): in particular the
root `(texCAt …).ord i` matches `QPBXY.rootT … i`. -/
theorem linv_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    LInv (runTrees F γ ω L j) (texCAt F γ ω L j) ∧
      CBT (F.runAt γ ω L j).1.st.k (runTrees F γ ω L j) := by
  have hP : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have hmono := hP.a_mono
  have h2 := (QPFacts.run_inv h hω L 0).1.pend.p2
  have hJ := fun j' => (QPFacts.run_inv h hω L j').1.wf.j2
  have hG := QUBxTreeRun.good_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) hP (fun _ => le_rfl)
    (QUBxTreeRun.startPos_canon h hω L)
  refine linv_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par)
    (fun j' => MassOK.of_good (hG j'))
    (QPBXTCCover.nGood_run _ _ _ _ _ _ hmono h2 hJ)
    (fun j' => ?_) (fun j' => ?_) j
  · have hk := runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
      (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j'
    have h' := hG j'
    rw [← hk] at h'
    exact MassOK.of_good (QUBxTreeRun.good_pass (F.Pr γ ω) _ hP le_rfl h')
  · exact QPBXTCCover.nGood_pass (F.Pr γ ω) _ (hJ j')
      (QUTreeCover.cGood_run _ _ _ _ _ _ hmono h2 hJ j')
      (QPBXTCCover.nGood_run _ _ _ _ _ _ hmono h2 hJ j')

end Canon

end QPBXTCLink

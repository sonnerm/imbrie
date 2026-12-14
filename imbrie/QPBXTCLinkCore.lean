import imbrie.QPBXTCCover
import imbrie.QPBXMEx
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # QPBXTCLinkCore · TREE-LINK, the tree-local layer (package C5 TREE-LINK, Y8)

Round QA (2026-12-08), package **C5 TREE-LINK**; log `QP_TCLINK_log.md`, handoff `handoff_TCLINK.md`.

`QPBXTC.TL t cut Cls p e` mixes two things: a *structural* match of the exposed region of `e` with
the actual tree `t` (and the key of every creation note), and a *cut* condition (every cut note sits
at a `Cls` position; every crowded principal's note is cut). This file separates them.

* `TM y e` (**tree match**, intrinsic: no positions, no cut): the structural part, with at every
  note `m` over a subtree `y` the note facts `NI y m` (mass = grade, leaf sites inside the note's
  extent, crowd leaves of `y` at clocks `≤ m.k`; strictly `< m.k` unless `m` is the creation note of
  the word `y`); at a crowd leaf the colleague's note has `ext = sites`.
* `Occ e p b q m` (**occurrences**, CEx only): the note `m` occurs at the absolute position `q`
  (`b = false`: as a note; `b = true`: as `offd (note m _)`) of the exposed region of `e` placed at `p`.
* `tl_of_tm`: `TM` plus the cut condition at the occurrences gives `TL`.
* **Collision lemmas** (what the cut condition needs, on a tree with NodeCover and leaf masses
  `≥ 1`): `stop_of_key` (a note whose key is the key of a stop `p'` is a stop wherever it occurs:
  same leaves if comparable, fully covered by `p'` if not) and `covered_of_crowd` (a note whose
  sites are a crowd leaf's sites and whose leaves lie in those sites is fully covered by the crowd
  leaf, unless the crowd leaf lies below it). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXM QPBXTC QUBxTree QUY1Tree

namespace QPBXTCLink

variable {L : ℕ}

/-! ## 1. Note facts -/

/-- **Crowd clock bound**: every crowd leaf of the tree has clock `< b`. -/
def CB (b : ℕ) : AT → Prop
  | .leaf k _ c _ => k = .crowd → c < b
  | .word _ _ _ _ s g => CB b s ∧ CB b g
  | .gnil => True
  | .gcons _ _ _ p cs r => CB b p ∧ CB b cs ∧ CB b r
  | .cnil => True
  | .ccons y r => CB b y ∧ CB b r
  | .split _ y => CB b y

theorem CB.mono {b b' : ℕ} (hb : b ≤ b') : ∀ t : AT, CB b t → CB b' t
  | .leaf _ _ _ _, h => fun hk => lt_of_lt_of_le (h hk) hb
  | .word _ _ _ _ s g, h => ⟨CB.mono hb s h.1, CB.mono hb g h.2⟩
  | .gnil, _ => trivial
  | .gcons _ _ _ p cs r, h => ⟨CB.mono hb p h.1, CB.mono hb cs h.2.1, CB.mono hb r h.2.2⟩
  | .cnil, _ => trivial
  | .ccons y r, h => ⟨CB.mono hb y h.1, CB.mono hb r h.2⟩
  | .split _ y, h => CB.mono hb y h

/-- `CB` at a child. -/
theorem cb_child {b : ℕ} {t c : AT} {i : ℕ} (h : CB b t) (hc : QUY1Tree.child t i = some c) :
    CB b c := by
  cases t with
  | leaf => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | word _ _ _ _ s g =>
    rcases i with _ | _ | i <;> simp only [QUY1Tree.child, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | gnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | gcons _ _ _ p cs r =>
    rcases i with _ | _ | _ | i <;> simp only [QUY1Tree.child, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | cnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | ccons y r =>
    rcases i with _ | _ | i <;> simp only [QUY1Tree.child, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | split _ y =>
    rcases i with _ | i <;> simp only [QUY1Tree.child, Option.some.injEq, reduceCtorEq] at hc
    subst hc; exact h

/-- `CB` at a subtree. -/
theorem cb_sub {b : ℕ} : ∀ (r : List ℕ) (t z : AT), CB b t → QUY1Tree.sub t r = some z → CB b z
  | [], t, z, h, hz => by simp only [QUY1Tree.sub, Option.some.injEq] at hz; subst hz; exact h
  | i :: r, t, z, h, hz => by
    rw [QUY1Tree.sub_cons] at hz
    cases hc : QUY1Tree.child t i with
    | none => rw [hc] at hz; cases hz
    | some c =>
      rw [hc] at hz
      exact cb_sub r c z (cb_child h hc) hz

/-- **The note facts** of a note `m` over a subtree `z`: mass = grade, leaf sites inside the
extent, crowd leaves at clocks `≤ m.k`. -/
structure NI (z : AT) (m : Note L) : Prop where
  mass : z.mass = m.grade
  sites : QUTreeCover.lsites z ⊆ QPBXY.natSites m.ext
  clk : CB (m.k + 1) z

/-! ## 2. The tree match -/

mutual
/-- **The tree match** (intrinsic form of `QPBXTC.TL` without the cut). -/
inductive TM : AT → CEx L → Prop
  | note {y : AT} {m : Note L} {e : CEx L} :
      NI y m → TM y e → (IsWordC e → QPBXY.atKey y = some (QPBXY.noteKey m)) →
        (¬ IsWordC e → CB m.k y) → TM y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TM y e → TM y (.conj T e)
  | start {X : Op L} {ms c : ℕ} {iv : Finset ℕ} : TM (.leaf .start ms c iv) (.leaf .start X)
  | table {X : Op L} {ms c : ℕ} {iv : Finset ℕ} : TM (.leaf .table ms c iv) (.leaf .table X)
  | res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} {ms c : ℕ}
      {iv : Finset ℕ} : TM (.leaf .res ms c iv) (.res lg e n sh D)
  | pinch {y : AT} {e : CEx L} : TM y e → TM (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TM y e → TM (.split false y) (.offd e)
  | crowd {m : Note L} {e : CEx L} {ms : ℕ} :
      m.ext = m.sites → TM (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) (.offd (.note m e))
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} :
      TM ys s → TMG gs (List.ofFn sh) → TM (.word c' sk iv x ys gs) (.word c s n sh)
/-- The colleague list. -/
inductive TMG : AT → List (CEx L) → Prop
  | nil : TMG .gnil []
  | cons {σ : QPBXT.SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TM pr prin → TMC csT (List.ofFn cs) → TMG r rest →
        TMG (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- The connector list. -/
inductive TMC : AT → List (CEx L) → Prop
  | nil : TMC .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} :
      TM y e → TMC r rest → TMC (.ccons y r) (e :: rest)
end

/-! ## 3. Occurrences -/

mutual
/-- **Occurrences of notes** in the exposed region of `e` placed at `p`: `Occ e p false q m` (a note
`m` at position `q`), `Occ e p true q m` (an `offd (note m _)` at `q`). -/
inductive Occ : CEx L → List ℕ → Bool → List ℕ → Note L → Prop
  | here {m : Note L} {e : CEx L} {p : List ℕ} : Occ (.note m e) p false p m
  | crowd {m : Note L} {e : CEx L} {p : List ℕ} : Occ (.offd (.note m e)) p true p m
  | note {m : Note L} {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      Occ e p b q m' → Occ (.note m e) p b q m'
  | conj {T : Op L} {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      Occ e p b q m' → Occ (.conj T e) p b q m'
  | pinch {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      Occ e (p ++ [0]) b q m' → Occ (.pinch e) p b q m'
  | offd {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      Occ e (p ++ [0]) b q m' → Occ (.offd e) p b q m'
  | seed {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p : List ℕ} {b : Bool} {q : List ℕ}
      {m' : Note L} : Occ s (p ++ [0]) b q m' → Occ (.word c s n sh) p b q m'
  | gens {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p : List ℕ} {b : Bool} {q : List ℕ}
      {m' : Note L} : OccG (List.ofFn sh) (p ++ [1]) b q m' → Occ (.word c s n sh) p b q m'
/-- Occurrences in a colleague list. -/
inductive OccG : List (CEx L) → List ℕ → Bool → List ℕ → Note L → Prop
  | prin {σ : QPBXT.SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p : List ℕ} {b : Bool}
      {q : List ℕ} {m' : Note L} :
      Occ prin (p ++ [0]) b q m' → OccG (.shell σ c κ0 prin n nums cs :: rest) p b q m'
  | conns {σ : QPBXT.SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p : List ℕ} {b : Bool}
      {q : List ℕ} {m' : Note L} :
      OccC (List.ofFn cs) (p ++ [1]) b q m' → OccG (.shell σ c κ0 prin n nums cs :: rest) p b q m'
  | rest {e : CEx L} {rest : List (CEx L)} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      OccG rest (p ++ [2]) b q m' → OccG (e :: rest) p b q m'
/-- Occurrences in a connector list. -/
inductive OccC : List (CEx L) → List ℕ → Bool → List ℕ → Note L → Prop
  | head {e : CEx L} {rest : List (CEx L)} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      Occ e (p ++ [0]) b q m' → OccC (e :: rest) p b q m'
  | rest {e : CEx L} {rest : List (CEx L)} {p : List ℕ} {b : Bool} {q : List ℕ} {m' : Note L} :
      OccC rest (p ++ [1]) b q m' → OccC (e :: rest) p b q m'
end

/-! ## 4. From the match to `TL` -/

theorem sub_snoc {t y c : AT} {p : List ℕ} {i : ℕ} (h : QUY1Tree.sub t p = some y)
    (hc : child y i = some c) : QUY1Tree.sub t (p ++ [i]) = some c := by
  rw [QUY1Tree.sub_append, h]
  show (child y i).bind (fun c => QUY1Tree.sub c []) = some c
  rw [hc]; rfl

/-- The cut condition at the note occurrences of `e` at `p`. -/
def NoteOK (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) (e : CEx L) (p : List ℕ) : Prop :=
  ∀ q m z, Occ e p false q m → QUY1Tree.sub t q = some z → NI z m →
    (CB m.k z ∨ QPBXY.atKey z = some (QPBXY.noteKey m)) → cut m = true → Cls q

/-- The cut condition at the crowd occurrences of `e` at `p`. -/
def CrowdOK (t : AT) (cut : Note L → Bool) (e : CEx L) (p : List ℕ) : Prop :=
  ∀ q m ms, Occ e p true q m →
    QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites →
      cut m = true

def NoteOKG (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) (l : List (CEx L))
    (p : List ℕ) : Prop :=
  ∀ q m z, OccG l p false q m → QUY1Tree.sub t q = some z → NI z m →
    (CB m.k z ∨ QPBXY.atKey z = some (QPBXY.noteKey m)) → cut m = true → Cls q

def CrowdOKG (t : AT) (cut : Note L → Bool) (l : List (CEx L)) (p : List ℕ) : Prop :=
  ∀ q m ms, OccG l p true q m →
    QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites →
      cut m = true

def NoteOKC (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) (l : List (CEx L))
    (p : List ℕ) : Prop :=
  ∀ q m z, OccC l p false q m → QUY1Tree.sub t q = some z → NI z m →
    (CB m.k z ∨ QPBXY.atKey z = some (QPBXY.noteKey m)) → cut m = true → Cls q

def CrowdOKC (t : AT) (cut : Note L → Bool) (l : List (CEx L)) (p : List ℕ) : Prop :=
  ∀ q m ms, OccC l p true q m →
    QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites →
      cut m = true

section Link
variable {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop}

mutual
/-- **`TL` from the tree match and the cut condition at the occurrences.** -/
theorem tl_of_tm : ∀ {y : AT} {e : CEx L} {p : List ℕ}, TM y e → QUY1Tree.sub t p = some y →
    NoteOK t cut Cls e p → CrowdOK t cut e p → TL t cut Cls p e
  | _, _, _, .note (m := m) (e := e) hNI hT hK hC, hs, hN, hCr => by
    by_cases hc : cut m = true
    · refine .noteCut hc (hN _ _ _ .here hs hNI ?_ hc)
      by_cases hw : IsWordC e
      · exact Or.inr (hK hw)
      · exact Or.inl (hC hw)
    · have hc' : cut m = false := Bool.eq_false_iff.mpr hc
      exact .note hc' (tl_of_tm hT hs (fun q m z ho => hN q m z (.note ho))
        (fun q m ms ho => hCr q m ms (.note ho))) (fun hw => ⟨_, hs, hK hw⟩)
  | _, _, _, .conj hT, hs, hN, hCr =>
      .conj (tl_of_tm hT hs (fun q m z ho => hN q m z (.conj ho))
        (fun q m ms ho => hCr q m ms (.conj ho)))
  | _, _, _, .start, hs, _, _ => .start hs
  | _, _, _, .table, hs, _, _ => .table hs
  | _, _, _, .res, hs, _, _ => .res hs
  | _, _, _, .pinch hT, hs, hN, hCr =>
      .pinch hs (tl_of_tm hT (sub_snoc hs rfl) (fun q m z ho => hN q m z (.pinch ho))
        (fun q m ms ho => hCr q m ms (.pinch ho)))
  | _, _, _, .offd hT, hs, hN, hCr =>
      .offd hs (tl_of_tm hT (sub_snoc hs rfl) (fun q m z ho => hN q m z (.offd ho))
        (fun q m ms ho => hCr q m ms (.offd ho)))
  | _, _, _, .crowd hx, hs, _, hCr => .crowd hs (hCr _ _ _ .crowd hs hx)
  | _, _, _, .word hS hG, hs, hN, hCr =>
      .word hs (tl_of_tm hS (sub_snoc hs rfl) (fun q m z ho => hN q m z (.seed ho))
          (fun q m ms ho => hCr q m ms (.seed ho)))
        (tlg_of_tmg hG (sub_snoc hs rfl) (fun q m z ho => hN q m z (.gens ho))
          (fun q m ms ho => hCr q m ms (.gens ho)))

theorem tlg_of_tmg : ∀ {y : AT} {l : List (CEx L)} {p : List ℕ}, TMG y l →
    QUY1Tree.sub t p = some y → NoteOKG t cut Cls l p → CrowdOKG t cut l p → TLG t cut Cls p l
  | _, _, _, .nil, hs, _, _ => .nil hs
  | _, _, _, .cons hP hC hR, hs, hN, hCr =>
      .cons hs (tl_of_tm hP (sub_snoc hs rfl) (fun q m z ho => hN q m z (.prin ho))
          (fun q m ms ho => hCr q m ms (.prin ho)))
        (tlc_of_tmc hC (sub_snoc hs rfl) (fun q m z ho => hN q m z (.conns ho))
          (fun q m ms ho => hCr q m ms (.conns ho)))
        (tlg_of_tmg hR (sub_snoc hs rfl) (fun q m z ho => hN q m z (.rest ho))
          (fun q m ms ho => hCr q m ms (.rest ho)))

theorem tlc_of_tmc : ∀ {y : AT} {l : List (CEx L)} {p : List ℕ}, TMC y l →
    QUY1Tree.sub t p = some y → NoteOKC t cut Cls l p → CrowdOKC t cut l p → TLC t cut Cls p l
  | _, _, _, .nil, hs, _, _ => .nil hs
  | _, _, _, .cons hE hR, hs, hN, hCr =>
      .cons hs (tl_of_tm hE (sub_snoc hs rfl) (fun q m z ho => hN q m z (.head ho))
          (fun q m ms ho => hCr q m ms (.head ho)))
        (tlc_of_tmc hR (sub_snoc hs rfl) (fun q m z ho => hN q m z (.rest ho))
          (fun q m ms ho => hCr q m ms (.rest ho)))
end

end Link

/-! ## 5. Collision lemmas -/

section Collide

/-- **Every leaf of a well-shaped tree has mass `≥ 1`** (`AT.Sh`: coefficient leaves have mass `≥ 1`,
colleague and connector lists hold only coefficients). -/
theorem pos_of_sh : ∀ (t : AT) (s : Srt), AT.Sh s t → ∀ l ∈ lpos t, 1 ≤ leafMass t l
  | .leaf _ m _ _, s, h, l, hl => by
    cases s with
    | coef =>
      simp only [lpos, Finset.mem_singleton] at hl
      subst hl
      have h' : 1 ≤ m := h
      simpa [leafMass, QUY1Tree.sub] using h'
    | gens => exact h.elim
    | conns k => exact h.elim
  | .word _ _ _ _ sd g, s, h, l, hl => by
    cases s with
    | coef =>
      obtain ⟨h1, h2, -⟩ := h
      simp only [lpos, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
      · rw [leafMass_cons (t := .word _ _ _ _ sd g) (c := sd) (i := 0) rfl]
        exact pos_of_sh sd _ h1 l' hl'
      · rw [leafMass_cons (t := .word _ _ _ _ sd g) (c := g) (i := 1) rfl]
        exact pos_of_sh g _ h2 l' hl'
    | gens => exact h.elim
    | conns k => exact h.elim
  | .gnil, _, _, l, hl => by simp only [lpos, Finset.notMem_empty] at hl
  | .gcons _ _ _ p cs r, s, h, l, hl => by
    cases s with
    | coef => exact h.elim
    | gens =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only [lpos, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with (⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩
      · rw [leafMass_cons (t := .gcons _ _ _ p cs r) (c := p) (i := 0) rfl]
        exact pos_of_sh p _ h1 l' hl'
      · rw [leafMass_cons (t := .gcons _ _ _ p cs r) (c := cs) (i := 1) rfl]
        exact pos_of_sh cs _ h2 l' hl'
      · rw [leafMass_cons (t := .gcons _ _ _ p cs r) (c := r) (i := 2) rfl]
        exact pos_of_sh r _ h3 l' hl'
    | conns k => exact h.elim
  | .cnil, _, _, l, hl => by simp only [lpos, Finset.notMem_empty] at hl
  | .ccons y r, s, h, l, hl => by
    cases s with
    | coef => exact h.elim
    | gens => exact h.elim
    | conns k =>
      cases k with
      | zero => exact h.elim
      | succ k =>
        obtain ⟨h1, h2⟩ := h
        simp only [lpos, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
        · rw [leafMass_cons (t := .ccons y r) (c := y) (i := 0) rfl]
          exact pos_of_sh y _ h1 l' hl'
        · rw [leafMass_cons (t := .ccons y r) (c := r) (i := 1) rfl]
          exact pos_of_sh r _ h2 l' hl'
  | .split _ y, s, h, l, hl => by
    cases s with
    | coef =>
      simp only [lpos, Finset.mem_image] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      rw [leafMass_cons (t := .split _ y) (c := y) (i := 0) rfl]
      exact pos_of_sh y _ h l' hl'
    | gens => exact h.elim
    | conns k => exact h.elim

/-- The mass in a key is the node's mass. -/
theorem atKey_mass {y : AT} {c ms : ℕ} {iv : Finset ℕ} (h : QPBXY.atKey y = some (c, ms, iv)) :
    ms = y.mass := by
  cases y with
  | leaf k m c' iv' =>
    simp only [QPBXY.atKey, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]; rfl
  | word c' sk iv' x s g =>
    simp only [QPBXY.atKey, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]; rfl
  | gnil => simp only [QPBXY.atKey, reduceCtorEq] at h
  | gcons => simp only [QPBXY.atKey, reduceCtorEq] at h
  | cnil => simp only [QPBXY.atKey, reduceCtorEq] at h
  | ccons => simp only [QPBXY.atKey, reduceCtorEq] at h
  | split => simp only [QPBXY.atKey, reduceCtorEq] at h

theorem below_mono {t : AT} {p q : List ℕ} (h : p <+: q) : below t q ⊆ below t p := by
  intro l hl
  obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
  exact Finset.mem_filter.2 ⟨hl1, h.trans hl2⟩

/-- **Nested nodes of equal mass have the same leaves** (all leaf masses `≥ 1`). -/
theorem below_eq_of_mass {t y z : AT} {p q : List ℕ} (hpos : ∀ l ∈ lpos t, 1 ≤ leafMass t l)
    (hpq : p <+: q) (hy : QUY1Tree.sub t p = some y) (hz : QUY1Tree.sub t q = some z)
    (hm : y.mass = z.mass) : below t p = below t q := by
  have hsub := below_mono (t := t) hpq
  have e1 := msub_eq_sum hy
  have e2 := msub_eq_sum hz
  have m1 : msub t p = y.mass := by unfold msub; rw [hy]
  have m2 : msub t q = z.mass := by unfold msub; rw [hz]
  have hsplit := Finset.sum_sdiff hsub (f := leafMass t)
  have hcard : ((below t p) \ (below t q)).card ≤
      ∑ l ∈ (below t p) \ (below t q), leafMass t l := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun l hl =>
      hpos l (below_sub t p (Finset.mem_sdiff.1 hl).1)
  have h0 : ((below t p) \ (below t q)).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
  exact Finset.Subset.antisymm h0 hsub

/-- **The stop classes read only the leaves below a position.** -/
theorem stop_congr {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ} {p q : List ℕ}
    (h : below t p = below t q) :
    QUY1Sharp.StopClass23 t ρ s θ p ↔ QUY1Sharp.StopClass23 t ρ s θ q := by
  unfold QUY1Sharp.StopClass23 QUY1Sharp.OneCell
  rw [h]

/-- **Fully covered by a disjoint node with the cells of `S`.** -/
theorem covered_of_cells {t z : AT} {ρ : ℕ → ℕ} {q p' : List ℕ} {S : Finset ℕ}
    (hz : QUY1Tree.sub t q = some z) (hS : QUTreeCover.lsites z ⊆ S)
    (hc : S.image ρ ⊆ (below t p').biUnion (leafCells t ρ)) (h1 : ¬ q <+: p') (h2 : ¬ p' <+: q) :
    QUY1Frontier.Covered (lpos t) (leafCells t ρ) (below t q) := by
  intro l0 hl0 x hx
  have hx' : x ∈ (below t q).biUnion (leafCells t ρ) := Finset.mem_biUnion.2 ⟨l0, hl0, hx⟩
  rw [QPBXTCCover.below_cells t q z hz ρ] at hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.1 (hc (Finset.mem_image_of_mem ρ (hS hy)))
  refine ⟨l, below_sub t p' hl, ?_, hxl⟩
  intro hlq
  exact Finset.disjoint_left.1 (below_disjoint t h2 h1) hl hlq

/-- **The weak-stop clause at an occurrence** (key collision): a note over `z` at `q` whose key is the
key of a stop `p'` makes `q` a stop. Comparable positions: equal mass, so equal leaves; incomparable
ones: `q` is fully covered by `p'` (NodeCover at `p'`, leaf sites of `z` in the note's extent). -/
theorem stop_of_key {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ}
    (hpos : ∀ l ∈ lpos t, 1 ≤ leafMass t l)
    (hNC : ∀ p y c ms iv, QUY1Tree.sub t p = some y → QPBXY.atKey y = some (c, ms, iv) →
      (below t p).biUnion (leafCells t ρ) = iv.image ρ)
    {q : List ℕ} {z : AT} {m : Note L} (hz : QUY1Tree.sub t q = some z) (hm : NI z m)
    {p' : List ℕ} {y : AT} (hy : QUY1Tree.sub t p' = some y)
    (hk : QPBXY.atKey y = some (QPBXY.noteKey m)) (hst : QUY1Sharp.StopClass23 t ρ s θ p') :
    QUY1Sharp.StopClass23 t ρ s θ q := by
  have hmy : y.mass = z.mass := by rw [hm.mass]; exact (atKey_mass hk).symm
  by_cases h1 : q <+: p'
  · exact (stop_congr (below_eq_of_mass hpos h1 hz hy hmy.symm)).2 hst
  by_cases h2 : p' <+: q
  · exact (stop_congr (below_eq_of_mass hpos h2 hy hz hmy)).1 hst
  refine Or.inr (Or.inl (covered_of_cells hz hm.sites ?_ h1 h2))
  rw [hNC p' y _ _ _ hy hk]

/-- **The crowd clause at an occurrence**: a node `z` at `q` whose leaf sites lie in the sites `S` of
a crowd leaf at `p'` not below `q` is fully covered by that leaf. -/
theorem covered_of_crowd {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ} {q : List ℕ} {z : AT}
    {S : Finset ℕ} (hz : QUY1Tree.sub t q = some z) (hS : QUTreeCover.lsites z ⊆ S)
    {p' : List ℕ} {ms c : ℕ} (hp : QUY1Tree.sub t p' = some (.leaf .crowd ms c S))
    (h1 : ¬ q <+: p') : QUY1Sharp.StopClass23 t ρ s θ q := by
  have h2 : ¬ p' <+: q := by
    rintro ⟨r, rfl⟩
    cases r with
    | nil => exact h1 (by rw [List.append_nil])
    | cons i r =>
      rw [QUY1Tree.sub_append, hp] at hz
      simp only [Option.bind_some, QUY1Tree.sub, QUY1Tree.child, Option.bind_none,
        reduceCtorEq] at hz
  refine Or.inr (Or.inl (covered_of_cells hz hS ?_ h1 h2))
  rw [QPBXTCCover.below_cells t p' _ hp ρ]
  rfl

end Collide

end QPBXTCLink

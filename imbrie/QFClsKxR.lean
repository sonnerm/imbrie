import imbrie.QFClsNES
import imbrie.QFClsTrS
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPT2CatCode
import imbrie.QRL6

/-! # QFClsKxR · proof of `RowOriginStmt` (row origin in a frame path)

QA workflow, lead `cls`, round 2, worker `cls-r2-kx`. New file. Induction on the labeled monomial, following the
clauses of `QRL6.tagP`; each child case prepends the matching frame. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPBXT QPBXTC

namespace QFClsKxR

open CLEx QRL6 QFClsTrS

variable {L : ℕ}

/-- the conclusion of `RowOriginStmt` for a fixed term and row -/
def Orig (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) (x : List ℕ × SInfo L × KRow) : Prop :=
  ∃ fs : List (Frame L),
    (∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L)
        (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
        (as : Fin n → CLEx L),
      τ = plugAll fs (.shell x.2.1 c κ0 S0 z0 z0' a0 n nums S z z' as) ∧
        x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')) ∨
    (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (S0 : Finset (Fin L))
        (z0 z0' : Config L) (a : CLEx L),
      τ = plugAll fs (.un (.shell x.2.1 c κ n cs) S0 z0 z0' a) ∧
        x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0'))

theorem orig_cons (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (f : Frame L) (a : CLEx L) (h : Orig plusAt val a x) : Orig plusAt val (f.plug a) x := by
  obtain ⟨fs, h | h⟩ := h
  · obtain ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, h1, h2⟩ := h
    exact ⟨f :: fs, Or.inl ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, by simp [plugAll, h1], h2⟩⟩
  · obtain ⟨c, κ, n, cs, S0, z0, z0', a', h1, h2⟩ := h
    exact ⟨f :: fs, Or.inr ⟨c, κ, n, cs, S0, z0, z0', a', by simp [plugAll, h1], h2⟩⟩

/-- the list-level version for a generator or connector slot: the child equals the plugged node, so the
update is the identity -/
theorem orig_slot_wgen (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (m : ℕ)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L) (k : Fin m)
    (h : Orig plusAt val (as k) x) :
    Orig plusAt val (.word c S0 z0 z0' a0 m S z z' as) x := by
  obtain ⟨fs, h | h⟩ := h
  · obtain ⟨c', κ0, S0', z0₁, z0₁', a1, n, nums, S1, z1, z1', as1, h1, h2⟩ := h
    refine ⟨Frame.wgen c S0 z0 z0' a0 m S z z' as k :: fs, Or.inl ⟨c', κ0, S0', z0₁, z0₁', a1, n, nums,
      S1, z1, z1', as1, ?_, h2⟩⟩
    simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]
  · obtain ⟨c', κ, n, cs, S0', z0₁, z0₁', a', h1, h2⟩ := h
    refine ⟨Frame.wgen c S0 z0 z0' a0 m S z z' as k :: fs, Or.inr ⟨c', κ, n, cs, S0', z0₁, z0₁', a',
      ?_, h2⟩⟩
    simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]

theorem orig_slot_sconn (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
    (as : Fin n → CLEx L) (k : Fin n)
    (h : Orig plusAt val (as k) x) :
    Orig plusAt val (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) x := by
  obtain ⟨fs, h | h⟩ := h
  · obtain ⟨c', κ0', S0', z0₁, z0₁', a1, n', nums', S1, z1, z1', as1, h1, h2⟩ := h
    refine ⟨Frame.sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k :: fs, Or.inl ⟨c', κ0', S0', z0₁, z0₁', a1,
      n', nums', S1, z1, z1', as1, ?_, h2⟩⟩
    simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]
  · obtain ⟨c', κ, n', cs, S0', z0₁, z0₁', a', h1, h2⟩ := h
    refine ⟨Frame.sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k :: fs, Or.inr ⟨c', κ, n', cs, S0', z0₁, z0₁',
      a', ?_, h2⟩⟩
    simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]

theorem orig_aux (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) :
    ∀ (p : List ℕ) (x : List ℕ × SInfo L × KRow), x ∈ tagP plusAt val τ p → Orig plusAt val τ x := by
  induction τ with
  | opq e => intro p x hx; simp [tagP] at hx
  | un k S z z' a ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact orig_cons plusAt val x (Frame.un k S z z') a (ih _ x hx)
    · cases k with
      | pinch => simp at hx
      | offd => simp at hx
      | conj T => simp at hx
      | note T => simp at hx
      | shell σ c κ n cs =>
        simp only [List.mem_map] at hx
        obtain ⟨h, hh, rfl⟩ := hx
        exact ⟨[], Or.inr ⟨c, κ, n, cs, S, z, z', a, rfl, hh⟩⟩
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact orig_cons plusAt val x (Frame.wseed c S0 z0 z0' m S z z' as) a0 (ih0 _ x hx)
    · rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      rw [List.mem_ofFn] at hl
      obtain ⟨k, rfl⟩ := hl
      exact orig_slot_wgen plusAt val x c S0 z0 z0' a0 m S z z' as k (ih k _ x hxl)
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact orig_cons plusAt val x (Frame.sprin σ c κ0 S0 z0 z0' n nums S z z' as) a0 (ih0 _ x hx)
    · simp only [List.mem_map] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact ⟨[], Or.inl ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, rfl, hh⟩⟩
    · rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      rw [List.mem_ofFn] at hl
      obtain ⟨k, rfl⟩ := hl
      exact orig_slot_sconn plusAt val x σ c κ0 S0 z0 z0' a0 n nums S z z' as k (ih k _ x hxl)

theorem rowOrigin : QFClsNES.RowOriginStmt := by
  intro L plusAt val τ p x hx
  exact orig_aux plusAt val τ p x hx

end QFClsKxR

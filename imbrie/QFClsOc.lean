import imbrie.QFClsR3S

/-! # QFClsOc · proofs of `RowOriginPosStmt` and `NodePosRunStmt` (positions of frame paths)

QA workflow, lead `cls`, round 3, worker `cls-r3-oc`. New file. Induction on the labeled monomial following the
clauses of `QRL6.tagP`, as `QFClsKxR.orig_aux`, carrying the position `x.1 = p ++ posAll fs`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsOc

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS QFClsR3S

variable {L : ℕ}

@[simp] theorem posAll_nil : posAll ([] : List (Frame L)) = [] := by simp [posAll]

@[simp] theorem posAll_cons (f : Frame L) (fs : List (Frame L)) :
    posAll (f :: fs) = Frame.slot f ++ posAll fs := by simp [posAll]

/-- `Orig` with the position -/
def OrigP (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) (p : List ℕ)
    (x : List ℕ × SInfo L × KRow) : Prop :=
  ∃ fs : List (Frame L), x.1 = p ++ posAll fs ∧
    ((∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L)
        (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
        (as : Fin n → CLEx L),
      τ = plugAll fs (.shell x.2.1 c κ0 S0 z0 z0' a0 n nums S z z' as) ∧
        x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')) ∨
    (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (S0 : Finset (Fin L))
        (z0 z0' : Config L) (a : CLEx L),
      τ = plugAll fs (.un (.shell x.2.1 c κ n cs) S0 z0 z0' a) ∧
        x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')))

theorem origP_cons (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (f : Frame L) (a : CLEx L) (p : List ℕ) (h : OrigP plusAt val a (p ++ Frame.slot f) x) :
    OrigP plusAt val (f.plug a) p x := by
  obtain ⟨fs, hp, h | h⟩ := h
  · obtain ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, h1, h2⟩ := h
    exact ⟨f :: fs, by simp [hp, List.append_assoc],
      Or.inl ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, by simp [plugAll, h1], h2⟩⟩
  · obtain ⟨c, κ, n, cs, S0, z0, z0', a', h1, h2⟩ := h
    exact ⟨f :: fs, by simp [hp, List.append_assoc],
      Or.inr ⟨c, κ, n, cs, S0, z0, z0', a', by simp [plugAll, h1], h2⟩⟩

theorem origP_slot_wgen (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (m : ℕ)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L) (k : Fin m)
    (p : List ℕ)
    (h : OrigP plusAt val (as k) (p ++ 1 :: List.replicate k.val 2) x) :
    OrigP plusAt val (.word c S0 z0 z0' a0 m S z z' as) p x := by
  obtain ⟨fs, hp, h | h⟩ := h
  · obtain ⟨c', κ0, S0', z0₁, z0₁', a1, n, nums, S1, z1, z1', as1, h1, h2⟩ := h
    refine ⟨Frame.wgen c S0 z0 z0' a0 m S z z' as k :: fs, ?_, Or.inl ⟨c', κ0, S0', z0₁, z0₁', a1, n, nums,
      S1, z1, z1', as1, ?_, h2⟩⟩
    · simp [hp, Frame.slot, List.append_assoc]
    · simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]
  · obtain ⟨c', κ, n, cs, S0', z0₁, z0₁', a', h1, h2⟩ := h
    refine ⟨Frame.wgen c S0 z0 z0' a0 m S z z' as k :: fs, ?_, Or.inr ⟨c', κ, n, cs, S0', z0₁, z0₁', a',
      ?_, h2⟩⟩
    · simp [hp, Frame.slot, List.append_assoc]
    · simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]

theorem origP_slot_sconn (plusAt : ℕ → Config L) (val : KRow → ℝ) (x : List ℕ × SInfo L × KRow)
    (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
    (as : Fin n → CLEx L) (k : Fin n) (p : List ℕ)
    (h : OrigP plusAt val (as k) (p ++ 1 :: (List.replicate k.val 1 ++ [0])) x) :
    OrigP plusAt val (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) p x := by
  obtain ⟨fs, hp, h | h⟩ := h
  · obtain ⟨c', κ0', S0', z0₁, z0₁', a1, n', nums', S1, z1, z1', as1, h1, h2⟩ := h
    refine ⟨Frame.sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k :: fs, ?_, Or.inl ⟨c', κ0', S0', z0₁, z0₁', a1,
      n', nums', S1, z1, z1', as1, ?_, h2⟩⟩
    · simp [hp, Frame.slot, List.append_assoc]
    · simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]
  · obtain ⟨c', κ, n', cs, S0', z0₁, z0₁', a', h1, h2⟩ := h
    refine ⟨Frame.sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k :: fs, ?_, Or.inr ⟨c', κ, n', cs, S0', z0₁, z0₁',
      a', ?_, h2⟩⟩
    · simp [hp, Frame.slot, List.append_assoc]
    · simp only [plugAll, Frame.plug, ← h1, Function.update_eq_self]

theorem origP_aux (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) :
    ∀ (p : List ℕ) (x : List ℕ × SInfo L × KRow), x ∈ tagP plusAt val τ p → OrigP plusAt val τ p x := by
  induction τ with
  | opq e => intro p x hx; simp [tagP] at hx
  | un k S z z' a ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact origP_cons plusAt val x (Frame.un k S z z') a p (ih _ x hx)
    · cases k with
      | pinch => simp at hx
      | offd => simp at hx
      | conj T => simp at hx
      | note T => simp at hx
      | shell σ c κ n cs =>
        simp only [List.mem_map] at hx
        obtain ⟨h, hh, rfl⟩ := hx
        exact ⟨[], by simp, Or.inr ⟨c, κ, n, cs, S, z, z', a, rfl, hh⟩⟩
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact origP_cons plusAt val x (Frame.wseed c S0 z0 z0' m S z z' as) a0 p (ih0 _ x hx)
    · rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      rw [List.mem_ofFn] at hl
      obtain ⟨k, rfl⟩ := hl
      exact origP_slot_wgen plusAt val x c S0 z0 z0' a0 m S z z' as k p (ih k _ x hxl)
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
    intro p x hx
    simp only [tagP, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact origP_cons plusAt val x (Frame.sprin σ c κ0 S0 z0 z0' n nums S z z' as) a0 p (ih0 _ x hx)
    · simp only [List.mem_map] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact ⟨[], by simp, Or.inl ⟨c, κ0, S0, z0, z0', a0, n, nums, S, z, z', as, rfl, hh⟩⟩
    · rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      rw [List.mem_ofFn] at hl
      obtain ⟨k, rfl⟩ := hl
      exact origP_slot_sconn plusAt val x σ c κ0 S0 z0 z0' a0 n nums S z z' as k p (ih k _ x hxl)

theorem rowOriginPos : QFClsR3S.RowOriginPosStmt := by
  intro L plusAt val τ p x hx
  exact origP_aux plusAt val τ p x hx

theorem nodePosRun (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) : QFClsR3S.NodePosRunStmt F γ cut := by
  intro L ω j i t _hcap τ hτ x hx hr
  obtain ⟨fs, hp, hrest⟩ := rowOriginPos L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ [] x hx
  obtain ⟨q, hq, hsh⟩ := QRL6G.tagPF_shO hτ hx hr
  exact ⟨fs, q, by simpa using hp, hq, hsh, hrest⟩

end QFClsOc

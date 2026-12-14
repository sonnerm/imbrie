import imbrie.QAPairRun

/-! # Transport of pending origins under a change of one coordinate -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

inductive ELS (J : Move D) (c : ℝ) : (Disorder → List (QPMRStart.PE L)) → List (I1ZRoster.ROrig L) → Prop
  | nil {xs : Disorder → List (QPMRStart.PE L)} : (∀ x, xs x = []) → ELS J c xs []
  | cons {xs : Disorder → List (QPMRStart.PE L)} {r : I1ZRoster.ROrig L} {rs : List (I1ZRoster.ROrig L)}
      (f : Disorder → r.fam.idx → Prefix.Regular L) (t : Disorder → List (QPMRStart.PE L)) :
      (∀ x, xs x = ⟨r, f x⟩ :: t x) → (∀ j, Reg J c (fun x => f x j) (r.fam.term j)) →
      ELS J c t rs → ELS J c xs (r :: rs)

theorem ELS.congr {c : ℝ} {xs xs' : Disorder → List (QPMRStart.PE L)} {rs : List (I1ZRoster.ROrig L)} (h : ELS J c xs rs)
    (e : ∀ x, xs x = xs' x) : ELS J c xs' rs := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem els_append {c : ℝ} {xs xs' : Disorder → List (QPMRStart.PE L)} {rs rs' : List (I1ZRoster.ROrig L)}
    (h : ELS J c xs rs) (h' : ELS J c xs' rs') : ELS J c (fun x => xs x ++ xs' x) (rs ++ rs') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons f t e hf _ ih => exact ELS.cons f _ (fun x => by simp [e x]) hf ih

theorem els_rot {c : ℝ} {xs : Disorder → List (QPMRStart.PE L)} {rs : List (I1ZRoster.ROrig L)} (h : ELS J c xs rs)
    {gs : Disorder → List (Prefix.Generator L)} {gs' : List (I1ZRoster.RT L)} (hg : LS J 1 gs gs') :
    ELS J c (fun x => (xs x).map (QPMRStart.rotE (gs x) gs'))
      (rs.map fun r => { r with fam := r.fam.rotate gs' }) := by
  induction h with
  | nil e => exact ELS.nil fun x => by simp [e x]
  | @cons xs0 r rs0 f t e hf _ ih =>
    refine ELS.cons (r := { r with fam := r.fam.rotate gs' })
      (fun x j => Prefix.scale ((j.2.1.factorial : ℝ)⁻¹)
        ((Prefix.layer (gs x) [f x j.1] j.2.1).getD j.2.2.val (QPMRStart.dT false)))
      (fun x => (t x).map (QPMRStart.rotE (gs x) gs')) (fun x => ?_) (fun j => ?_) ih
    · rw [e x]; rfl
    · obtain ⟨i, m, pp⟩ := j
      have hl := ls_layer hg (ls_single (hf i)) m
      exact scale (hl.get pp.val pp.2) ((m.factorial : ℝ)⁻¹) ((m.factorial : ℚ)⁻¹) (by push_cast; rfl) (by positivity)

theorem els_zipWith {c : ℝ} {xs : Disorder → List (Prefix.Regular L)} {ys : List (I1ZRoster.RT L)}
    (h : LS J 1 xs ys)
    (E : Disorder → Prefix.Regular L → I1ZRoster.RT L → QPMRStart.PE L) (g : I1ZRoster.RT L → I1ZRoster.ROrig L)
    (hent : ∀ (f : Disorder → Prefix.Regular L) (y : I1ZRoster.RT L), y ∈ ys → Reg J 1 f y →
      ∃ F : Disorder → (g y).fam.idx → Prefix.Regular L, (∀ x, E x (f x) y = ⟨g y, F x⟩) ∧
        ∀ j, Reg J c (fun x => F x j) ((g y).fam.term j)) :
    ELS J c (fun x => List.zipWith (E x) (xs x) ys) (ys.map g) := by
  induction h with
  | nil e => exact ELS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    obtain ⟨F, hF, hFr⟩ := hent hd _ (by simp) hh
    exact ELS.cons F (fun x => List.zipWith (E x) (t x) _) (fun x => by simp [e x, hF x]) hFr (ih (fun f y hy => hent f y (List.mem_cons_of_mem _ hy)))

theorem els_lookup {c : ℝ} {xs : Disorder → List (QPMRStart.PE L)} {rs : List (I1ZRoster.ROrig L)} (h : ELS J c xs rs) :
    ∀ (p : ℕ) (hp : p < rs.length) (j : (rs[p]).fam.idx),
      Reg J c (fun x => QPMRStart.lookup (xs x) p rs[p] j) (rs[p].fam.term j) := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 r rs0 f t e hf _ ih =>
    intro p hp j
    cases p with
    | zero =>
      have e2 : (fun x => QPMRStart.lookup (xs0 x) 0 r j) = fun x => f x j :=
        funext fun x => by rw [e x]; exact QPMRStart.lookup_zero _ _ _ j
      exact e2 ▸ hf j
    | succ p =>
      have hp' : p < rs0.length := by simpa using hp
      have e2 : (fun x => QPMRStart.lookup (xs0 x) (p + 1) (rs0[p]'hp') j) =
          fun x => QPMRStart.lookup (t x) p (rs0[p]'hp') j :=
        funext fun x => by rw [e x]; exact QPMRStart.lookup_succ _ _ _ _ _
      exact e2 ▸ ih p hp' j

end QAPair

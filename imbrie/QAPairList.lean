import imbrie.QAPairData
import imbrie.QPMRStart

/-! # Aligned lists of terms at two disorder samples -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

inductive LS (J : Move D) (c : ℝ) {b : Bool} : (Disorder → List (Prefix.Term L b)) → List (I1ZRoster.RT L) → Prop
  | nil {xs : Disorder → List (Prefix.Term L b)} : (∀ x, xs x = []) → LS J c xs []
  | cons {xs : Disorder → List (Prefix.Term L b)} {y : I1ZRoster.RT L} {ys : List (I1ZRoster.RT L)}
      (h : Disorder → Prefix.Term L b) (t : Disorder → List (Prefix.Term L b)) :
      (∀ x, xs x = h x :: t x) → Reg J c h y → LS J c t ys → LS J c xs (y :: ys)

variable {c c' : ℝ}

theorem LS.congr {b : Bool} {xs xs' : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)}
    (h : LS J c xs ys) (e : ∀ x, xs x = xs' x) : LS J c xs' ys := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem LS.lsk {b : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)} (h : LS J c xs ys) :
    ∀ x, I1ZSkel.LSk (xs x) ys := by
  induction h with
  | nil e => intro x; rw [e x]; rfl
  | cons h t e hh _ ih => intro x; rw [e x]; exact I1ZSkel.lsk_cons.mpr ⟨hh.1 x, ih x⟩

theorem ls_append {b : Bool} {xs xs' : Disorder → List (Prefix.Term L b)} {ys ys' : List (I1ZRoster.RT L)}
    (h : LS J c xs ys) (h' : LS J c xs' ys') : LS J c (fun x => xs x ++ xs' x) (ys ++ ys') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons hd t e hh _ ih => exact LS.cons hd _ (fun x => by simp [e x]) hh ih

theorem ls_single {b : Bool} {f : Disorder → Prefix.Term L b} {y : I1ZRoster.RT L} (h : Reg J c f y) :
    LS J c (fun x => [f x]) [y] := LS.cons f (fun _ => []) (fun _ => rfl) h (LS.nil fun _ => rfl)

theorem ls_filter {b : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)}
    {p : Prefix.Term L b → Bool} {q : I1ZRoster.RT L → Bool} (h : LS J c xs ys)
    (hpq : ∀ a y, I1ZSkel.skOf a = y.sk → p a = q y) :
    LS J c (fun x => (xs x).filter p) (ys.filter q) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | @cons xs y ys hd t e hh _ ih =>
    by_cases hq : q y = true
    · rw [List.filter_cons_of_pos hq]
      refine LS.cons hd (fun x => (t x).filter p) (fun x => ?_) hh ih
      rw [e x, List.filter_cons_of_pos (by rw [hpq _ _ (hh.1 x)]; exact hq)]
    · rw [List.filter_cons_of_neg hq]
      refine ih.congr fun x => ?_
      rw [e x, List.filter_cons_of_neg (by rw [hpq _ _ (hh.1 x)]; exact hq)]

theorem ls_flatMap {b d : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)}
    {B : Disorder → Prefix.Term L b → List (Prefix.Term L d)} {g : I1ZRoster.RT L → List (I1ZRoster.RT L)} (h : LS J c xs ys)
    (hB : ∀ (f : Disorder → Prefix.Term L b) y, Reg J c f y → LS J c' (fun x => B x (f x)) (g y)) :
    LS J c' (fun x => (xs x).flatMap (B x)) (ys.flatMap g) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    rw [List.flatMap_cons]
    refine (ls_append (hB hd _ hh) ih).congr fun x => ?_
    simp [e x]

theorem ls_map {b d : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)}
    {M : Disorder → Prefix.Term L b → Prefix.Term L d} {g : I1ZRoster.RT L → I1ZRoster.RT L} (h : LS J c xs ys)
    (hM : ∀ (f : Disorder → Prefix.Term L b) y, Reg J c f y → Reg J c' (fun x => M x (f x)) (g y)) :
    LS J c' (fun x => (xs x).map (M x)) (ys.map g) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    exact LS.cons (fun x => M x (hd x)) (fun x => (t x).map (M x)) (fun x => by simp [e x])
      (hM hd _ hh) ih

theorem ls_map_mem {b d : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)}
    {M : Disorder → Prefix.Term L b → Prefix.Term L d} {g : I1ZRoster.RT L → I1ZRoster.RT L} (h : LS J c xs ys)
    (hM : ∀ (f : Disorder → Prefix.Term L b) y, y ∈ ys → Reg J c f y → Reg J c' (fun x => M x (f x)) (g y)) :
    LS J c' (fun x => (xs x).map (M x)) (ys.map g) := by
  induction h with
  | nil e => exact LS.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    exact LS.cons (fun x => M x (hd x)) (fun x => (t x).map (M x)) (fun x => by simp [e x])
      (hM hd _ (by simp) hh) (ih (fun f y hy => hM f y (List.mem_cons_of_mem _ hy)))

theorem ls_range {b : Bool} (N : ℕ) {f : ℕ → Disorder → List (Prefix.Term L b)} {g : ℕ → List (I1ZRoster.RT L)}
    (h : ∀ k, LS J c (f k) (g k)) :
    LS J c (fun x => (List.range N).flatMap fun k => f k x) ((List.range N).flatMap g) := by
  induction N with
  | zero => exact LS.nil fun _ => rfl
  | succ N ih =>
    rw [List.range_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ls_append ih (h N)

theorem LS.get {b : Bool} {xs : Disorder → List (Prefix.Term L b)} {ys : List (I1ZRoster.RT L)} (h : LS J c xs ys) :
    ∀ (p : ℕ) (hp : p < ys.length), Reg J c (fun x => (xs x).getD p (QPMRStart.dT b)) ys[p] := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 y0 ys0 hd t e hh _ ih =>
    intro p hp
    cases p with
    | zero =>
      simpa only [e, List.getD_cons_zero, List.getElem_cons_zero] using hh
    | succ p =>
      have := ih p (by simpa using hp)
      simpa only [e, List.getD_cons_succ, List.getElem_cons_succ] using this

end QAPair

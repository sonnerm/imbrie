import imbrie.RecordStageRoster

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.RecordStage
open Birth.Geometry (Ival)
open Birth.Records (Record)
variable {L : ℕ}

/-- Spin-label locality, relative to the origin of the physical box. -/
def ReadsIn {α} (o : ℤ) (J : Ival) (row : Config L → α) :=
  ∀ s t, (∀ i : Fin L, J.Mem (o+i.val) → s i = t i) → row s = row t

namespace Principal

def BankLocal (p : Principal L) (ω : Disorder) := ∀ j : p.Idx,
  ReadsIn p.o (p.atom j).supp.ival (fun s => (((p.atom j).expr ω) s s).re)

private theorem left_same (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω)
    (j : p.Idx) (l r : ℕ) (s t : Config L)
    (out : ¬(p.atom j).supp.ival.Mem (p.inner.lo-(l+1:ℕ))) :
    p.gap ω s t j (l+1) r = p.gap ω s t j l r := by
  have h (u : Config L) (i : Fin L) (hi : (p.atom j).supp.ival.Mem (p.o+i.val)) :
      p.labels (l+1) r u i = p.labels l r u i := by
    have ne : p.o+i.val ≠ p.inner.lo-(l+1:ℕ) := fun e => out (e ▸ hi)
    unfold labels ScaleRun.plusReset
    split_ifs <;> first | rfl | omega
  exact congrArg₂ (· - ·) (locality j _ _ (h s)) (locality j _ _ (h t))

private theorem right_same (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω)
    (j : p.Idx) (l r : ℕ) (s t : Config L)
    (out : ¬(p.atom j).supp.ival.Mem (p.inner.hi+(r+1:ℕ))) :
    p.gap ω s t j l (r+1) = p.gap ω s t j l r := by
  have h (u : Config L) (i : Fin L) (hi : (p.atom j).supp.ival.Mem (p.o+i.val)) :
      p.labels l (r+1) u i = p.labels l r u i := by
    have ne : p.o+i.val ≠ p.inner.hi+(r+1:ℕ) := fun e => out (e ▸ hi)
    unfold labels ScaleRun.plusReset
    split_ifs <;> first | rfl | omega
  exact congrArg₂ (· - ·) (locality j _ _ (h s)) (locality j _ _ (h t))

theorem omitted_entry (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω)
    (s t : Config L) (l r : ℕ) (key : Key p.Idx) (mem : key ∈ allKeys p.Idx l r)
    (skip : ¬p.included l r key) : p.multiplier ω s t l r key = 0 := by
  cases l with
  | zero =>
    cases r with
    | zero =>
      obtain rfl := List.mem_singleton.mp mem
      exact (skip True.intro).elim
    | succ r =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      have h := p.right_same ω locality j 0 r s t skip
      simp [multiplier,oneEnd,Four.b,corners,h]
  | succ l =>
    cases r with
    | zero =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      have h := p.left_same ω locality j l 0 s t skip
      simp [multiplier,oneEnd,Four.e,corners,h]
    | succ r =>
      rcases List.mem_append.mp mem with hm | hm
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
        rcases not_and_or.mp skip with h | h
        · simp [multiplier,single,Four.mixed,corners,p.left_same ω locality j l _ s t h]
        · simp [multiplier,single,Four.mixed,corners,p.right_same ω locality j _ r s t h]
      · obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
        rcases not_and_or.mp skip with h | h
        · simp [multiplier,double,Four.b,corners,p.right_same ω locality i _ r s t h]
        · simp [multiplier,double,Four.c,Four.e,corners,p.left_same ω locality j l _ s t h]

private theorem filter_sum {A : Type} [AddMonoid A] {α} (f : α → A) (q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, q x = false → f x = 0) :
    ((xs.filter q).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases e : q x
    · simp [e,tail,h x List.mem_cons_self e]
    · simp [e,tail]

theorem retained_sum (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω)
    (s t : Config L) (l r : ℕ) :
    ((p.keys l r).map (p.multiplier ω s t l r)).sum =
      ((allKeys p.Idx l r).map (p.multiplier ω s t l r)).sum := by
  apply filter_sum
  intro k hk h
  exact p.omitted_entry ω locality s t l r k hk (of_decide_eq_false h)

end Principal
end ImbrieModel.RecordStage

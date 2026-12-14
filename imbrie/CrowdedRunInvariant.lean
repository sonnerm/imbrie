import imbrie.CrowdedPhysical

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Records (Clock)
variable {d : Setup} {L : ℕ}

/-- A constructor invariant is checked on occurrences and on the residual syntax
of an exposed tail. A tail may be exposed repeatedly as the run advances. -/
structure Rules (d : Setup) (L : ℕ) (u : Disorder) where
  reg : Word d.o L → Prop
  generator : Word d.o L → Prop
  pre : Producer.Deferred d L → Prop
  exposed : ∀ t M, pre t → (∀ x ∈ (t.openAt u M).1, reg (x.word u)) ∧ pre (t.openAt u M).2
  promoted : ∀ x, reg x → reg (Stage.promote x)
  scaled : ∀ x c, reg x → reg (Series.scale c x)
  attached : ∀ g x c w t, g.data.supp.ival.Meets x.data.supp.ival →
    generator g → reg x → reg (bracket g x c w t)
  split : ∀ s β k a x, reg x → reg (Stage.diag s β k a x) ∧ reg (Stage.off s β k a x)
  shells : ∀ s β k a x, (Stage.principal s β k a x).crowded = true →
    reg x → (∀ z ∈ s.bank, reg z) → ∀ z ∈ Stage.gen s β k a x, generator z

namespace Rules
variable {u : Disorder} (v : Rules d L u)

def All (xs : List (Word d.o L)) := ∀ x ∈ xs, v.reg x
def Gens (xs : List (Word d.o L)) := ∀ x ∈ xs, v.generator x

def Safe : Tail d L → Prop
  | .prefix p => v.pre p
  | .series f _ => ∀ m, v.All (f m)
  | .rotate gs _ t => v.Gens gs ∧ Safe t
  | .add l r => Safe l ∧ Safe r

def Holds (s : State d L) := v.All s.regular ∧ v.All s.bank ∧ v.Safe s.tail

private theorem flat {α} (xs : List α) (f : α → List (Word d.o L))
    (h : ∀ i ∈ xs, v.All (f i)) : v.All (xs.flatMap f) := by
  intro x hx; obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx; exact h i hi x hx

private theorem both {xs ys : List (Word d.o L)} (h : v.All xs) (j : v.All ys) : v.All (xs++ys) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (j x)

theorem layer (gs xs : List (Word d.o L)) (t : Clock) (m : ℕ) (hg : v.Gens gs) (hx : v.All xs) :
    v.All (Series.layer gs xs t m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro y hy
    obtain ⟨g,hm,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
    split at hy
    next h => obtain rfl := List.mem_singleton.mp hy; exact v.attached _ _ _ _ _ h (hg _ hm) (ih _ hx)
    next => contradiction

theorem expose (M : ℕ) (t : Tail d L) (h : v.Safe t) :
    v.All (t.expose u M).1 ∧ v.Safe (t.expose u M).2 := by
  induction t with
  | «prefix» p =>
    obtain ⟨hx,hr⟩ := v.exposed p M h
    refine ⟨?_,hr⟩; intro x hm
    change x ∈ (p.openAt u M).1.map (fun y => y.word u) at hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm; exact hx _ hz
  | series f b => exact ⟨v.flat _ _ (fun m _ => h (m+b)),h⟩
  | add a b ha hb =>
    obtain ⟨x,y⟩ := ha h.1; obtain ⟨z,w⟩ := hb h.2
    exact ⟨v.both x z,y,w⟩
  | rotate gs j old ih =>
    obtain ⟨x,y⟩ := ih h.2
    have all := fun m => v.layer gs _ j m h.1 x
    exact ⟨v.flat _ _ (fun m _ => all m),all,h.1,y⟩

theorem raised (M : ℕ) (s : State d L) (h : v.Holds s) : v.Holds (s.raise u M) := by
  obtain ⟨x,y⟩ := v.expose M s.tail h.2.2
  exact ⟨v.both h.1 x,h.2.1,y⟩

theorem weak (s : State d L) (β : ℝ) (k a b N : ℕ) (hc : Stage.allCrowded s β k a b) (h : v.Holds s) :
    v.Holds (Stage.weak s β k a b u N) := by
  have chosen : v.All (Stage.chosen s a b) := fun x hx => h.1 x (List.mem_filter.mp hx).1
  have carry : v.All (Stage.carry s a b) := fun x hx => h.1 x (List.mem_filter.mp hx).1
  have gs : v.Gens (Stage.gs s β k a b) := by
    intro z hz; obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hz
    exact v.shells s β k a x (hc x hx) (chosen x hx) h.2.1 z hz
  have ds : v.All (Stage.ds s β k a b) := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact (v.split s β k a x (chosen x hx)).1
  have os : v.All (Stage.os s β k a b) := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact (v.split s β k a x (chosen x hx)).2
  let t : Clock := ⟨k,.bch,0⟩
  have f (m : ℕ) : v.All (Series.correction (Stage.gs s β k a b) (Stage.os s β k a b) (Stage.ordinary s β k a b) t m) := by
    apply v.both _ (v.layer _ _ t _ gs (v.both ds carry))
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact v.scaled _ _ (v.layer _ _ t _ gs os _ hx)
  have atoms : v.All (Stage.atoms s β k a b) := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact v.promoted y (ds y hy)
  exact ⟨v.both carry (v.flat _ _ (fun m _ => f m)),v.both h.2.1 atoms,⟨gs,h.2.2⟩,f⟩

theorem run (d : ScaleRun.Volume.Params) (C : ℝ) (L : ℕ) (v : Rules (Volume.setup d C) L d.ω)
    (base : v.Holds (Volume.first d C L (d.scale 0) (d.scale 1)).state) (k : ℕ) :
    v.Holds (Volume.state (Volume.run d C L k)) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Volume.run]; split
    next n s r h => simpa only [h] using ih
    next s h =>
      rw [h] at ih
      unfold Volume.step; dsimp only; split
      · exact ih
      next hn =>
        have hc : Stage.allCrowded s.state d.β k _ _ := fun x hx => by
          simpa using List.find?_eq_none.mp hn x hx
        have post := v.weak _ _ _ _ _ (d.scale (k+1)-1) hc ih
        split
        · exact post
        · exact v.raised _ _ post
        · exact post
end Rules

def physicalRules (d : Setup) (L : ℕ) (u : Disorder) : Rules d L u where
  reg x := Physical d.o false x.data
  generator x := Physical d.o true x.data
  pre _ := True
  exposed _ _ _ := ⟨fun x _ => x.physical u,trivial⟩
  promoted _ h := ⟨h.adjoint,h.fixed,h.buffer⟩
  scaled x c := physical_scale x c
  attached g x c w t _ := physical_bracket g x c w t
  split s β k a x h := ⟨Stage.physical_diag s β k a x h,Stage.physical_off s β k a x h⟩
  shells s β k a x _ hx hb := Stage.physical_gen s β k a x hx hb

theorem Volume.run_physical (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (physicalRules (setup d C) L d.ω).Holds (state (run d C L k)) := by
  apply Rules.run
  refine ⟨?_,?_,trivial⟩
  all_goals
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    have hv := v.physical d.ω
    exact ⟨hv.adjoint,hv.fixed,hv.buffer⟩

theorem Volume.selected_inverse (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (x : Word d.o L) (w : Disorder)
    (hx : x ∈ Stage.chosen (state (run d C L k)) (d.scale k) (d.scale (k+1)))
    (hc : (Stage.principal (state (run d C L k)) d.β k (d.scale k) x).crowded = true) :
    let s := state (run d C L k)
    let p := Stage.principal s d.β k (d.scale k) x
    p.Ports w ∧ p.ResetLocal w ∧ total w (Stage.gen s d.β k (d.scale k) x) = p.whole w ∧ p.R w = p.low w := by
  have h := (run_physical d C L k).1 x (List.mem_filter.mp hx).1
  exact ⟨Stage.ports _ _ _ _ _ h w,Stage.reset _ _ _ _ _ w,Stage.inverse_residual _ _ _ _ _ h hc w⟩

end ImbrieModel.CrowdedRun

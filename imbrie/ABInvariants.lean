import imbrie.ABRun
import imbrie.CrowdedRunBox
import imbrie.CrowdedRunSpan
import imbrie.CrowdedInVolume

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularStage.Controller
open CrowdedRun RecordStage RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Clock)
variable {d : Setup} {L : ℕ} {u : Disorder} (v : Rules d L u)

def ShellRule := ∀ (s : State d L) β k a x, v.reg x → v.All s.bank → v.Gens (gen s β k a x)

private theorem flat {α} (xs : List α) (f : α → List (Word d.o L))
    (h : ∀ i ∈ xs, v.All (f i)) : v.All (xs.flatMap f) := by
  intro x hx; obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx; exact h i hi x hx

private theorem both {xs ys : List (Word d.o L)} (h : v.All xs) (j : v.All ys) : v.All (xs++ys) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (j x)

private theorem weak_holds (s : State d L) (β : ℝ) (k a b N : ℕ) (shells : ShellRule v) (h : v.Holds s) :
    v.Holds (weak s β k a b u N) := by
  have chosen : v.All (Stage.chosen s a b) := fun x hx => h.1 x (List.mem_filter.mp hx).1
  have carry : v.All (Stage.carry s a b) := fun x hx => h.1 x (List.mem_filter.mp hx).1
  have generators : v.Gens (gs s β k a b) := by
    intro z hz; obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hz
    exact shells s β k a x (chosen x hx) h.2.1 z hz
  have ds : v.All (Stage.ds s β k a b) := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact (v.split s β k a x (chosen x hx)).1
  have os : v.All (Stage.os s β k a b) := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact (v.split s β k a x (chosen x hx)).2
  let t : Clock := ⟨k,.bch,0⟩
  have f (m : ℕ) : v.All (Series.correction (gs s β k a b) (Stage.os s β k a b) (Stage.ordinary s β k a b) t m) := by
    apply both v _ (v.layer _ _ t _ generators (both v ds carry))
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact v.scaled _ _ (v.layer _ _ t _ generators os _ hx)
  have atoms : v.All (Stage.atoms s β k a b) := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact v.promoted y (ds y hy)
  exact ⟨both v carry (flat v _ _ (fun m _ => f m)),both v h.2.1 atoms,⟨generators,h.2.2⟩,f⟩


theorem run_holds (p : ScaleRun.Volume.Params) (C : ℝ) (L : ℕ)
    (v : Rules (Volume.setup p C) L p.ω) (shells : ShellRule v) (k : ℕ)
    (base : v.Holds (Volume.state (Volume.run p C L 0))) :
    v.Holds (Volume.state (run p C L k)) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [run]; split
    next _ _ _ eq => simpa only [eq] using ih
    next s eq =>
      rw [eq] at ih
      have post := weak_holds v s.state p.β k (p.scale k) (p.scale (k+1)) (p.scale (k+1)-1) shells ih
      unfold step; dsimp only; split
      · exact post
      · exact v.raised _ _ post
      · exact post

theorem run_box (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (boxRules (Volume.setup p C) L p.ω).Holds (Volume.state (run p C L k)) := by
  apply run_holds _ _ _ _ _ _ (Volume.run_box p C L 0)
  intro s β k a x hx hb g hg
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
  let P := Stage.principal s β k a x
  change (P.capped z.val.1 z.val.2.1 z.val.2.2).DependsOnBox
  apply CrowdedRun.Principal.capped_dependsOnBox_of_triad
  apply triad_box P _ _ _ hx
  intro D hD; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hD; exact hb y hy

theorem run_span (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) (hL : 0 < L) :
    (spanRules (Volume.setup p C) L p.ω hL).Holds (Volume.state (run p C L k)) := by
  apply run_holds _ _ _ _ _ _ (Volume.run_span p C L 0 hL)
  intro s β k a x hx hb g hg
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
  let P := Stage.principal s β k a x
  apply P.triad_span _ _ _ hx
  intro D hD; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hD; exact hb y hy

private theorem hull {I J K : Ival} (hi : I ≤ K) (hj : J ≤ K) : I.hull J ≤ K := by
  simp only [Ival.le_def,Ival.hull,Ival.ofEnds,Ival.hi] at *
  constructor <;> omega

theorem run_inVolume (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (inVolumeRules (Volume.setup p C) L p.ω).Holds (Volume.state (run p C L k)) := by
  apply run_holds _ _ _ _ _ _ (Volume.run_inVolume p C L 0)
  intro s β k a x hx hb g hg
  obtain ⟨⟨⟨l,r,key⟩,hz⟩,_,rfl⟩ := List.mem_map.mp hg
  let P := Stage.principal s β k a x
  have atom (j : P.Idx) : (P.atom j).supp.ival ≤ ScaleRun.FullBox.box p.o L := by
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_filter.mp (List.get_mem P.near j)).1
    change (P.near.get j).supp.ival ≤ _; rw [← e]; exact hb v hv
  change (P.capped l r key).supp.ival ≤ _
  have h : (P.triad l r key).supp.ival ≤ ScaleRun.FullBox.box p.o L := by
    cases key with
    | base => exact hx
    | left j | right j | both j => exact hull hx (atom j)
    | pair i j => exact hull (hull hx (atom i)) (atom j)
  unfold Principal.capped; split <;> exact h

theorem run_physical (p : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (physicalRules (Volume.setup p C) L p.ω).Holds (Volume.state (run p C L k)) := by
  apply run_holds _ _ _ _ _ _ (Volume.run_physical p C L 0)
  intro s β k a x hx hb g hg
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
  let P := Stage.principal s β k a x
  let t := P.triad z.val.1 z.val.2.1 z.val.2.2
  have phy : Physical p.o true t := Stage.physical_gen s β k a x hx hb _
    (List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩)
  change Physical p.o true (P.capped z.val.1 z.val.2.1 z.val.2.2)
  unfold Principal.capped; split
  · exact phy
  · refine ⟨?_,?_,phy.buffer⟩
    · intro w
      change star ((_ : ℂ) • t.expr w) = -((_ : ℂ) • t.expr w)
      have eq : star (t.expr w) = -t.expr w := phy.adjoint w
      simp [star_smul,eq]
    · intro w a b i hi ne
      change (_:ℂ) • t.expr w a b = 0
      rw [phy.fixed w a b i hi ne,smul_zero]

end ImbrieModel.RegularStage.Controller

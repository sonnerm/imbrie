import imbrie.CrowdedRunInvariant

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Record Support)
variable {d : Setup} {L : ℕ}

private theorem hull {I J K : Ival} (hi : I ≤ K) (hj : J ≤ K) : I.hull J ≤ K := by
  simp only [Ival.le_def,Ival.hull,Ival.ofEnds,Ival.hi] at *
  constructor <;> omega

theorem Occ.inVolume (x : Occ d L b) (u : Disorder) :
    (x.word u).data.supp.ival ≤ ScaleRun.FullBox.box d.o L := by
  obtain ⟨i,hi⟩ := x.insideVisit u
  have := i.isLt
  change ScaleRun.FullBox.footprint _ _ _ ≤ _
  simp only [ScaleRun.FullBox.footprint,ScaleRun.FullBox.box,Ival.le_def,Ival.hi,
    Ival.clip,Ival.pad,Ival.ofEnds,Ival.Mem] at *
  constructor <;> omega

def inVolumeRules (d : Setup) (L : ℕ) (u : Disorder) : Rules d L u where
  reg x := x.data.supp.ival ≤ ScaleRun.FullBox.box d.o L
  generator x := x.data.supp.ival ≤ ScaleRun.FullBox.box d.o L
  pre _ := True
  exposed _ _ _ := ⟨fun x _ => x.inVolume u,trivial⟩
  promoted _ h := h
  scaled _ _ h := h
  attached _ _ _ _ _ _ hg hx := hull hx hg
  split _ _ _ _ _ h := ⟨h,h⟩
  shells s β k a x _ hx hb z hz := by
    let p := Stage.principal s β k a x
    obtain ⟨⟨⟨l,r,key⟩,_⟩,_,rfl⟩ := List.mem_map.mp hz
    change (p.triad l r key).supp.ival ≤ _
    have atom (j : p.Idx) : (p.atom j).supp.ival ≤ ScaleRun.FullBox.box d.o L := by
      obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_filter.mp (List.get_mem p.near j)).1
      change (p.near.get j).supp.ival ≤ _; rw [← e]; exact hb v hv
    cases key with
    | base => exact hx
    | left j | right j | both j => exact hull hx (atom j)
    | pair i j => exact hull (hull hx (atom i)) (atom j)

theorem Volume.run_inVolume (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (inVolumeRules (setup d C) L d.ω).Holds (state (run d C L k)) := by
  apply Rules.run
  refine ⟨?_,?_,trivial⟩
  all_goals
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.inVolume d.ω

end ImbrieModel.CrowdedRun

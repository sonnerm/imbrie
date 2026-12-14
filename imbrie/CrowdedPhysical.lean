import imbrie.CrowdedPorts

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Record Support Clock)
variable {d : Setup} {L : ℕ} {o : ℤ}

private def Collar (o : ℤ) (L : ℕ) (s : Support) :=
  ∀ i : Fin L, o+i.val ∈ s.flips → ball i 1 ⊆ s.ival.chainSites o L

private theorem joinCollar {v z : Support} (hv : Collar o L v) (hz : Collar o L z) :
    Collar o L (v.join z) := by
  intro i hi j hj
  have lift {I J : Ival} (le : I ≤ J) (h : j ∈ I.chainSites o L) : j ∈ J.chainSites o L := by
    have m := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le.1.trans m.1,m.2.trans le.2⟩
  rcases Finset.mem_union.mp hi with h | h
  · exact lift (Ival.left_le_hull ..) (hv i h hj)
  · exact lift (Ival.right_le_hull ..) (hz i h hj)

private theorem mulFixed (A B : Op L) (i : Fin L)
    (ha : ∀ v t : Config L, v i ≠ t i → A v t = 0)
    (hb : ∀ v t : Config L, v i ≠ t i → B v t = 0)
    (v t : Config L) (hn : v i ≠ t i) : (A*B) v t = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  change A v z * B z t = 0
  by_cases eq : v i = z i
  · rw [hb z t (eq ▸ hn),mul_zero]
  · rw [ha v z eq,zero_mul]

theorem physical_bracket (g x : Word o L) (c w : ℝ) (t : Clock)
    (hg : Physical o true g.data) (hx : Physical o false x.data) :
    Physical o false (bracket g x c w t).data := by
  refine ⟨?_,?_,joinCollar hx.buffer hg.buffer⟩
  · intro u
    let A := g.data.expr u
    let V := x.data.expr u
    have hA : star A = -A := hg.adjoint u
    have hV : star V = V := hx.adjoint u
    change star ((c:ℂ) • (A*V-V*A)) = (c:ℂ) • (A*V-V*A)
    simp [star_smul,star_mul,hA,hV,sub_eq_add_neg,add_comm]
  · intro u v z i hi ne
    obtain ⟨a,b⟩ := Finset.notMem_union.mp hi
    have y := hx.fixed u
    have k := hg.fixed u
    have xx := fun v z => y v z i a
    have gg := fun v z => k v z i b
    change (c:ℂ) • ((g.data.expr u*x.data.expr u) v z-(x.data.expr u*g.data.expr u) v z) = _
    rw [mulFixed _ _ i gg xx v z ne,mulFixed _ _ i xx gg v z ne,sub_self,smul_zero]

theorem physical_scale (x : Word o L) (c : ℝ) (h : Physical o false x.data) :
    Physical o false (Series.scale c x).data := by
  refine ⟨?_,?_,h.buffer⟩
  · intro w
    change star ((c:ℂ) • x.data.expr w) = (c:ℂ) • x.data.expr w
    simp [star_smul,h.adjoint w]
  · intro w v t i hi ne
    change (c:ℂ) • x.data.expr w v t = 0
    rw [h.fixed w v t i hi ne,smul_zero]

theorem Stage.physical_gen (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hx : Physical d.o false x.data) (hb : ∀ z ∈ s.bank, Physical d.o false z.data) :
    ∀ z ∈ gen s β k a x, Physical d.o true z.data := by
  let p := principal s β k a x
  intro z h
  obtain ⟨⟨⟨l,r,key⟩,hz⟩,_,rfl⟩ := List.mem_map.mp h
  change Physical d.o true (p.triad l r key)
  have ho := physical_off s β k a x hx
  have atom (j : p.Idx) : Physical d.o false (p.atom j) := by
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_filter.mp (List.get_mem p.near j)).1
    change Physical d.o false (p.near.get j)
    rw [← e]; exact hb v hv
  have incl : p.source.supp.flips ⊆ (p.triad l r key).supp.flips := by
    cases key <;> simp [Principal.triad,Principal.inputs,Record.shell,Record.optJoin,Support.join,
      Principal.O,Record.offPart]
  refine ⟨?_,?_,?_⟩
  · intro w
    change star ((2:ℂ)⁻¹ • (_-star _)) = -((2:ℂ)⁻¹ • (_-star _))
    simp [star_smul,star_sub,← smul_neg,neg_sub]
  · intro w v t i hi ne
    have outside := fun h => hi (incl h)
    have raw (z y : Config L) (n : z i ≠ y i) : p.raw l r key w z y = 0 := by
      change (_:ℂ) * (off s β k a x).data.expr w z y = _
      rw [ho.fixed w z y i outside n,mul_zero]
    change ((2:ℂ)⁻¹ • (p.raw l r key w-star (p.raw l r key w))) v t = _
    simp [Matrix.star_apply,raw v t ne,raw t v (Ne.symm ne)]
  · cases key with
    | base => exact hx.buffer
    | left j | right j | both j => exact joinCollar hx.buffer (atom j).buffer
    | pair i j => exact joinCollar (joinCollar hx.buffer (atom i).buffer) (atom j).buffer

def PhysicalList (b : Bool) (xs : List (Word o L)) := ∀ x ∈ xs, Physical o b x.data

theorem physical_layer (gs xs : List (Word o L)) (t : Clock) (m : ℕ)
    (hg : PhysicalList true gs) (hx : PhysicalList false xs) :
    PhysicalList false (Series.layer gs xs t m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro x h
    obtain ⟨g,gm,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,vm,h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact physical_bracket _ _ _ _ _ (hg _ gm) (ih _ vm)
    · contradiction

theorem physical_correction (gs off ordinary : List (Word o L)) (t : Clock) (m : ℕ)
    (hg : PhysicalList true gs) (hp : PhysicalList false off) (ht : PhysicalList false ordinary) :
    PhysicalList false (Series.correction gs off ordinary t m) := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact physical_scale _ _ (physical_layer _ _ _ _ hg hp _ hv)
  · exact physical_layer _ _ _ _ hg ht _ h

end ImbrieModel.CrowdedRun

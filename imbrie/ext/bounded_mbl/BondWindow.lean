import imbrie.ext.bounded_mbl.FirstSweep
import imbrie.ext.bounded_mbl.ExteriorScale

/-! # The physical gap tests for the first sweep -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Leave one spectator on each side of the active pair when the chain permits it. -/
def bondWindowStart (j : Fin L) : ℕ := j.val-1

def bondWindowLength (j : Fin L) : ℕ := min L (j.val+3) - bondWindowStart j

theorem exists_block (a m : ℕ) (hm : 0 < m) (hend : a+m ≤ L) :
    ∃ (c : Composition L) (b : Fin c.length), c.sizeUpTo b = a ∧ c.blocksFun b = m := by
  let pre := List.replicate a 1
  let post := List.replicate (L-(a+m)) 1
  let c : Composition L := {
    blocks := pre ++ m :: post
    blocks_pos := by
      intro i hi
      simp only [List.mem_append,List.mem_cons] at hi
      rcases hi with h | rfl | h
      · have := List.eq_of_mem_replicate h; omega
      · exact hm
      · have := List.eq_of_mem_replicate h; omega
    blocks_sum := by simp [pre,post]; omega }
  let b : Fin c.length := ⟨pre.length, by simp [c,Composition.length]⟩
  refine ⟨c,b,?_,?_⟩
  · change ((pre ++ m :: post).take pre.length).sum = a
    simp [pre]
  · change (pre ++ m :: post)[pre.length] = m
    rw [List.getElem_append_right (by rfl : pre.length ≤ pre.length)]
    simp

theorem bond_window {j : Fin L} (hj : j.val+1 < L) :
    ∃ (c : Composition L) (b : Fin c.length) (x : Fin (c.blocksFun b))
      (hx : x.val+1 < c.blocksFun b), c.embedding b x = j ∧
        c.sizeUpTo b = bondWindowStart j ∧ c.blocksFun b = bondWindowLength j ∧
        c.blocksFun b ≤ 4 ∧ Shielded c b {x, ⟨x.val+1,hx⟩} := by
  let a := bondWindowStart j
  let m := bondWindowLength j
  have hstart : a = j.val-1 := rfl
  have hlen : m = min L (j.val+3)-a := rfl
  obtain ⟨c,b,ha,hm⟩ := exists_block a m (by omega) (by omega : a+m ≤ L)
  let x : Fin (c.blocksFun b) := ⟨j.val-a,by omega⟩
  have hxe : x.val = j.val-a := rfl
  have hx : x.val+1 < c.blocksFun b := by omega
  refine ⟨c,b,x,hx,Fin.ext (by rw [Composition.coe_embedding,ha]; omega),ha,hm,by omega,?_⟩
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · constructor <;> omega
  · constructor <;> dsimp only <;> omega

/-- Every physical hopping passing its own clipped window test is selected. -/
def goodHoppings (J Δ : ℝ) (ω : Disorder) (o L : ℕ) (δ : ℝ) : Finset (Fin L) :=
  open Classical in Finset.univ.filter fun j => j.val+1 < L ∧
    BoxSep J Δ ω (o+bondWindowStart j) (bondWindowLength j) δ

/-- A first sweep chosen entirely by the realization, including both boundary
bonds. Overlap of consecutive gap tests requires no independence. -/
theorem physical_first_sweep {J Δ δ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (ω : Disorder) (o L : ℕ) :
    let G := goodHoppings J Δ ω o L δ
    ∃ U : unitaryGroup (Config L) ℂ,
      ‖inEigenbasis U (boxHam J Δ ω o L) - partialHam J Δ ω o (Finset.univ \ G)‖ ≤
        G.card * (24*|J| * (32*|J|/(δ-12*|J|))) := by
  classical
  apply first_sweep_of_boxSep hδ hsmall
  intro j hg
  obtain ⟨hj,hbox⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨c,b,x,hx,he,ha,hm,h4,hF⟩ := bond_window hj
  exact ⟨c,b,x,hx,he,h4,hF,by rwa [ha,hm]⟩

/-- Each physical hopping left after the first sweep fails its own LLA test. -/
theorem LLA.law_not_goodHopping_le {J Δ δ ν C : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) (o : ℕ) {j : Fin L} (hj : j.val+1 < L) :
    law {ω | j ∉ goodHoppings J Δ ω o L δ} ≤
      ENNReal.ofReal (δ^ν * C^bondWindowLength j) := by
  simpa [goodHoppings,hj] using lla (o+bondWindowStart j) (bondWindowLength j) δ hδ

/-- At the length-four history threshold, every site of the window around a
remaining physical hopping belongs to a charged hull up to the window length. -/
theorem remaining_hopping_mem_hull {J Δ ν C κ : ℝ} (hν : 0 < ν) (hκ : 0 ≤ κ)
    {ω : Disorder} {o : ℕ} {j : Fin L} (hj : j.val+1 < L)
    (hbad : j ∉ goodHoppings J Δ ω o L (historyGap ν C 4))
    (i : Fin (bondWindowLength j)) {r : ℕ} (hr : r ≤ bondWindowLength j) :
    ω ∈ BondHistory.largeHull (gapCover J Δ (historyGap ν C)) κ (o+bondWindowStart j+i.val) r := by
  classical
  apply mem_largeHull_of_not_boxSep hκ _ i hr
  intro hbox
  apply hbad
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,?_⟩
  have hm : bondWindowLength j ≤ 4 := by unfold bondWindowLength bondWindowStart; omega
  intro s t hst
  exact (historyGap_antitone hν C hm).trans (hbox s t hst)

end BoundedMBL

import imbrie.QFEtStartCollar
import imbrie.QFEtR5Frz
import imbrie.SLPolar
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QFEtCol · D-ET2, the generator side (`QFEtR5Frz.CollarGenStmt`), proved

QA workflow, round five, lead `engtyi`, worker `et5-col`. New file; nothing existing is edited.
Proof: at the collar site `lo e` the local sample `ofBox e x` reads the coordinates `(lo e, 0/1/2)` of `x`
(field, transverse field, right bond), and its left bond `lo e − 1` is `0`.  If `S` meets the collar,
`CollarClosed` puts the three coordinates in `S`, the block is dilated by `u`
(`QFEtStartCollar.invert_leaf_block_dil` at `t = u`); otherwise nothing moves (`t = 1`).
If `lo e ∉ box e` (empty box, `hi e < lo e`) the whole block lies outside the box and is constant.
-/

set_option autoImplicit false

noncomputable section
open ImbrieModel

namespace QFEtCol
open QPT1Price QPRLT1 ImbrieModel.SLPolar

/-- The coordinate `(z, a)` of a site of the box. -/
def mk (e : CD.Key) {z : ℤ} (hz : z ∈ CD.box e) (a : Fin 3) : coords e :=
  ⟨(z, a), QPT2Cat.mem_crd hz a⟩

/-- **`ofBox` is coordinatewise at a site of the box** [Lean]. -/
theorem ofBox_site (e : CD.Key) (x : coords e → ℝ) {z : ℤ} (hz : z ∈ CD.box e) :
    field (ofBox e x) z = x (mk e hz 0) ∧ transverse (ofBox e x) z = x (mk e hz 1) ∧
      bond (ofBox e x) z = x (mk e hz 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ofBox, QPT2Cat.ofSample, field, transverse, bond, hz, mk] <;> rfl

/-- **The coordinate lemma at a site of the box** [Lean]: under a dilation by `u` on `S`, each of the three
block values at `z` is multiplied by `u` if its coordinate is in `S`, by `1` otherwise. -/
theorem ofBox_dil_site (e : CD.Key) (S : Finset (coords e)) (u : ℝ) (x : coords e → ℝ) {z : ℤ}
    (hz : z ∈ CD.box e) :
    field (ofBox e (dil S u x)) z = (if mk e hz 0 ∈ S then u else 1) * field (ofBox e x) z ∧
    transverse (ofBox e (dil S u x)) z = (if mk e hz 1 ∈ S then u else 1) * transverse (ofBox e x) z ∧
    bond (ofBox e (dil S u x)) z = (if mk e hz 2 ∈ S then u else 1) * bond (ofBox e x) z := by
  obtain ⟨h0, h1, h2⟩ := ofBox_site e x hz
  obtain ⟨g0, g1, g2⟩ := ofBox_site e (dil S u x) hz
  rw [g0, g1, g2, h0, h1, h2]
  unfold dil
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp

/-- **D-ET2, the generator side** [Lean]. -/
theorem collarGen : QFEtR5Frz.CollarGenStmt := by
  intro χ n γ e L S hC x u hu i hi s
  have hi0 : (0 : ℤ) + (i.val : ℤ) = CD.lo e := by rw [hi]; ring
  by_cases hz : CD.lo e ∈ CD.box e
  · by_cases hS : ∃ c ∈ S, c.1.1 = CD.lo e
    · have hall := hC hS
      have m0 : mk e hz 0 ∈ S := hall _ rfl
      have m1 : mk e hz 1 ∈ S := hall _ rfl
      have m2 : mk e hz 2 ∈ S := hall _ rfl
      obtain ⟨a0, a1, a2⟩ := ofBox_dil_site e S u x hz
      simp only [m0, ↓reduceIte] at a0
      simp only [m1, ↓reduceIte] at a1
      simp only [m2, ↓reduceIte] at a2
      refine QFEtStartCollar.invert_leaf_block_dil χ n γ hu (ofBox e x) (ofBox e (dil S u x)) 0 i
        ?_ ?_ ?_ ?_ s
      · rw [hi0]; exact a0
      · rw [hi0]; exact a1
      · rw [show (0 : ℤ) + (i.val : ℤ) - 1 = CD.lo e - 1 by rw [hi0],
          QRCol.ofBox_bond_left, QRCol.ofBox_bond_left]; ring
      · rw [hi0]; exact a2
    · have hn : ∀ c : coords e, c.1.1 = CD.lo e → c ∉ S := fun c hc hcS => hS ⟨c, hcS, hc⟩
      obtain ⟨a0, a1, a2⟩ := ofBox_dil_site e S u x hz
      have n0 : mk e hz 0 ∉ S := hn _ rfl
      have n1 : mk e hz 1 ∉ S := hn _ rfl
      have n2 : mk e hz 2 ∉ S := hn _ rfl
      simp only [n0, ↓reduceIte] at a0
      simp only [n1, ↓reduceIte] at a1
      simp only [n2, ↓reduceIte] at a2
      refine QFEtStartCollar.invert_leaf_block_dil χ n γ one_pos (ofBox e x) (ofBox e (dil S u x)) 0 i
        ?_ ?_ ?_ ?_ s
      · rw [hi0]; exact a0
      · rw [hi0]; exact a1
      · rw [show (0 : ℤ) + (i.val : ℤ) - 1 = CD.lo e - 1 by rw [hi0],
          QRCol.ofBox_bond_left, QRCol.ofBox_bond_left]; ring
      · rw [hi0]; exact a2
  · have hb : CD.lo e - 1 ∉ CD.box e := QRCol.lo_sub_one_not_mem e
    obtain ⟨f1, t1, b1⟩ := QRCol.ofBox_out e x hz
    obtain ⟨f2, t2, b2⟩ := QRCol.ofBox_out e (dil S u x) hz
    refine QFEtStartCollar.invert_leaf_block_dil χ n γ one_pos (ofBox e x) (ofBox e (dil S u x)) 0 i
      ?_ ?_ ?_ ?_ s
    · rw [hi0, f1, f2]; ring
    · rw [hi0, t1, t2]; ring
    · rw [show (0 : ℤ) + (i.val : ℤ) - 1 = CD.lo e - 1 by rw [hi0],
        QRCol.ofBox_bond_left, QRCol.ofBox_bond_left]; ring
    · rw [hi0, b1, b2]; ring

end QFEtCol

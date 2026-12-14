import imbrie.QRYCDist
import imbrie.PPDefs
import imbrie.QPT2CatCode
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef

/-! # QRYCDistS0 · Y1 leaf L2 (`S0GuardStmt`) and leaf L1 (`RegOrdStmt`), proved

Log: `QR_YC_log.md` §Y1. New file. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRYCDist

open PP PX.FH QPT2Cat QPBXTCCert QPBXTCCls QPGeoFz

/-- **L2**: under laminar guards containing the quantum intervals, `S0` is the changed sites plus the
guards meeting them. -/
theorem s0Guard : S0GuardStmt := by
  intro c h hLam hQS
  let W : Finset ℤ := act h ∪
    (c.hist.toFinset.filter fun Q => Q.k < h.t ∧ ¬ Disjoint (gS Q) (act h)).biUnion gS
  have memW : ∀ x, x ∈ W ↔ x ∈ act h ∨ ∃ Q ∈ c.hist, Q.k < h.t ∧ x ∈ gS Q ∧ ¬ Disjoint (gS Q) (act h) := by
    intro x
    simp only [W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro (hx | ⟨Q, ⟨hQ, hk, hd⟩, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨Q, hQ, hk, hx, hd⟩
    · rintro (hx | ⟨Q, hQ, hk, hx, hd⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨Q, ⟨hQ, hk, hd⟩, hx⟩
  have hcl : affStep c h.t W ⊆ W := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hx
    obtain ⟨Q, hQf, hxQ⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hQ, hQt, hdis⟩ := Finset.mem_filter.mp hQf
    have hQ' := List.mem_toFinset.mp hQ
    have hxS : x ∈ gS Q := hQS Q hQ' hxQ
    obtain ⟨w, hwQ, hwW⟩ := Finset.not_disjoint_iff.mp hdis
    rcases (memW w).mp hwW with hwa | ⟨Q1, hQ1, hk1, hw1, hd1⟩
    · refine (memW x).mpr (Or.inr ⟨Q, hQ', hQt, hxS, ?_⟩)
      exact Finset.not_disjoint_iff.mpr ⟨w, hwQ, hwa⟩
    · have hnd : ¬ Disjoint (gS Q) (gS Q1) := Finset.not_disjoint_iff.mpr ⟨w, hwQ, hw1⟩
      rcases hLam Q hQ' Q1 hQ1 hnd with hsub | hsub
      · exact (memW x).mpr (Or.inr ⟨Q1, hQ1, hk1, hsub hxS, hd1⟩)
      · refine (memW x).mpr (Or.inr ⟨Q, hQ', hQt, hxS, ?_⟩)
        obtain ⟨y, hy1, hya⟩ := Finset.not_disjoint_iff.mp hd1
        exact Finset.not_disjoint_iff.mpr ⟨y, hsub hy1, hya⟩
  have hS0 : S0 c h ⊆ W := S0_sub_of_closed (fun x hx => Finset.mem_union_left _ hx) hcl
  intro z hz
  exact (memW z).mp (hS0 hz)


/-! ## L1: components are order-convex and ordered -/

section Reg
variable {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ}

theorem gd_convex {b : PX.FH.BirthRec} {p r w : ℤ} (hp : Gd KA tg b p) (hr : Gd KA tg b r)
    (hw : (p ≤ w ∧ w ≤ r) ∨ (r ≤ w ∧ w ≤ p)) : Gd KA tg b w := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hr1, hr2⟩ := hr
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (p : ℝ) ≤ w := by exact_mod_cast h1
    have h2' : (w : ℝ) ≤ r := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · have h1' : (r : ℝ) ≤ w := by exact_mod_cast h1
    have h2' : (w : ℝ) ≤ p := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

theorem gd_lo (hKA : 0 ≤ KA) (b : PX.FH.BirthRec) : Gd KA tg b b.B.lo := by
  have h0 : 0 ≤ KA * (tg b : ℝ) := mul_nonneg hKA (Nat.cast_nonneg _)
  have hle : (b.B.lo : ℝ) ≤ b.B.hi := by exact_mod_cast b.B.le
  exact ⟨by linarith, by linarith⟩

theorem conn_mem {a b : PX.FH.BirthRec} (h : Conn cs KA tg a b) : a ∈ cs ↔ b ∈ cs := by
  induction h with
  | rel x y hxy => exact ⟨fun _ => hxy.2.1, fun _ => hxy.1⟩
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Between two guards of one assignment component every site is covered by a guard of the component. -/
theorem conn_cover (hKA : 0 ≤ KA) {a b : PX.FH.BirthRec} (h : Conn cs KA tg a b) : a ∈ cs →
    ∀ p r w : ℤ, Gd KA tg a p → Gd KA tg b r → ((p ≤ w ∧ w ≤ r) ∨ (r ≤ w ∧ w ≤ p)) →
      ∃ e ∈ cs, Conn cs KA tg a e ∧ Gd KA tg e w := by
  induction h with
  | rel x y hxy =>
    intro hx p r w hp hr hw
    obtain ⟨-, hy, m, hmx, hmy⟩ := hxy
    by_cases hpm : (p ≤ w ∧ w ≤ m) ∨ (m ≤ w ∧ w ≤ p)
    · exact ⟨x, hx, Relation.EqvGen.refl _, gd_convex hp hmx hpm⟩
    · refine ⟨y, hy, Relation.EqvGen.rel _ _ ⟨hx, hy, m, hmx, hmy⟩, gd_convex hmy hr ?_⟩
      omega
  | refl x =>
    intro hx p r w hp hr hw
    exact ⟨x, hx, Relation.EqvGen.refl _, gd_convex hp hr hw⟩
  | symm x y hxy ih =>
    intro hy p r w hp hr hw
    have hx : x ∈ cs := (conn_mem hxy).mpr hy
    obtain ⟨e, he, hce, hge⟩ := ih hx r p w hr hp (by tauto)
    exact ⟨e, he, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hce, hge⟩
  | trans x y z hxy hyz ih1 ih2 =>
    intro hx p r w hp hr hw
    have hy : y ∈ cs := (conn_mem hxy).mp hx
    have hq := gd_lo (tg := tg) hKA y
    by_cases hpq : (p ≤ w ∧ w ≤ y.B.lo) ∨ (y.B.lo ≤ w ∧ w ≤ p)
    · exact ih1 hx p y.B.lo w hp hq hpq
    · obtain ⟨e, he, hce, hge⟩ := ih2 hy y.B.lo r w hq hr (by omega)
      exact ⟨e, he, Relation.EqvGen.trans _ _ _ hxy hce, hge⟩

/-- **Components are order-convex.** -/
theorem reg_convex (hKA : 0 ≤ KA) {x y1 y2 w : ℤ} (h1 : y1 ∈ Reg cs KA tg x) (h2 : y2 ∈ Reg cs KA tg x)
    (hw1 : y1 ≤ w) (hw2 : w ≤ y2) : w ∈ Reg cs KA tg x := by
  unfold QPBXTCCls.Reg at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with hx
  · obtain ⟨b1, hb1, b1', hb1', hx1, hc1, hy1⟩ := h1
    obtain ⟨b2, hb2, b2', hb2', hx2, hc2, hy2⟩ := h2
    have h12 : Conn cs KA tg b1' b2' :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc1)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hb1, hb2, x, hx1, hx2⟩) hc2)
    obtain ⟨e, he, hce, hge⟩ := conn_cover hKA h12 hb1' y1 y2 w hy1 hy2 (Or.inl ⟨hw1, hw2⟩)
    exact ⟨b1, hb1, e, he, hx1, Relation.EqvGen.trans _ _ _ hc1 hce, hge⟩
  · rw [Set.mem_singleton_iff] at h1 h2 ⊢
    omega

/-- **L1**: distinct components are ordered. -/
theorem regOrd : RegOrdStmt := by
  intro cs KA tg hKA a b hab hne p hp q hq
  have ha := mem_reg_self (cs := cs) (KA := KA) (tg := tg) a
  have hb := mem_reg_self (cs := cs) (KA := KA) (tg := tg) b
  by_contra hlt
  push Not at hlt
  have hpq : q ≠ p := fun e => reg_disj hne hp (e ▸ hq)
  rcases lt_or_ge q a with hqa | hqa
  · exact reg_disj hne ha (reg_convex hKA hq hb hqa.le hab.le)
  · have hqa' : q ≠ a := fun e => reg_disj hne ha (e ▸ hq)
    exact reg_disj hne (reg_convex hKA ha hp (by omega) (by omega)) hq

end Reg

end QRYCDist

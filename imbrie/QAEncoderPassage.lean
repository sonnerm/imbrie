import imbrie.QAEncoderCredit
import imbrie.QAEncoderResets

/-! # Physical motion on the path to a connector jump

The path records the single child containing the target jump. A fork
can contribute only through a different child that can change the site.
At a carrier, only the principal is capable of such a change.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Sides
open Launch
variable {L n : ℕ}
variable {pl u v : Config L} {x : Fin L}
variable {p q : List ℕ} {A : Finset (List ℕ)}

def Moving (x : Fin L) (b : QPBXTC.CLEx L) : Prop := (x.val : ℤ) ∈ QPBXEncF.ndS b.lEvalC

theorem moves {a : QPBXTC.CLEx L} {o : Bool} {I : Finset ℤ} {g : QPBXEncF.Gd}
    (h : Thread.Witness a o I g u v) (hn : u x ≠ v x) : Moving x a := by
  have hh := h.entry
  cases o
  · exact QPBXBitsGeo.mem_img'.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,u,v,hh,hn⟩,rfl⟩
  · exact QPBXBitsGeo.mem_img'.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,v,u,hh,hn.symm⟩,rfl⟩

def inert (x : Fin L) : QPBXT.UKind L → Prop
  | .conj T => (x.val : ℤ) ∉ QPBXEncF.ndS T
  | _ => True

def Clear (x : Fin L) (A : Finset (List ℕ)) (q p : List ℕ) : QPBXTC.CLEx L → Prop
  | .opq _ => True
  | .un k .. => inert x k
  | .word _ _ _ _ a m _ _ _ as =>
    ∀ i : Fin (m+1), ¬ p ++ [i.val] <+: q →
      Moving x (Fin.cases a as i) → Visible A (p ++ [i.val])
  | .shell _ _ _ _ _ _ a .. =>
    ¬ p ++ [0,0] <+: q → Moving x a → Visible A (p ++ [0,0])

def Corridor (τ : QPBXTC.CLEx L) (x : Fin L) (A : Finset (List ℕ)) (q p : List ℕ) : Prop :=
  ∀ r, p <+: r → r <+: q → r ≠ q → ∀ b, atC τ r = some b → Clear x A q r b

theorem Corridor.descend {τ : QPBXTC.CLEx L} (h : Corridor τ x A q p) (s : List ℕ) :
    Corridor τ x A q (p ++ s) :=
  fun r hr => h r ((List.prefix_append p s).trans hr)

theorem Corridor.here {τ a : QPBXTC.CLEx L} (h : Corridor τ x A q p) (ht : atC τ p = some a)
    (hq : q ∈ addresses a p) : Clear x A q p a := by
  obtain ⟨_,hh⟩ := descends _ _ _ hq
  apply h p (List.prefix_refl _) ((List.prefix_append _ _).trans hh) _ a ht
  rintro rfl
  have := hh.length_le
  simp at this

theorem parent {a : QPBXTC.CLEx L} (h : q ∈ addresses a p) : p <+: q := by
  obtain ⟨_,h⟩ := descends _ _ _ h
  exact (List.prefix_append _ _).trans h

theorem not_other {i j : ℕ} (he : p ++ [i] <+: q) (hne : j ≠ i) : ¬ p ++ [j] <+: q := by
  intro hh
  exact hne (by simpa using (List.prefix_of_prefix_length_le hh he (by simp)).eq_of_length (by simp))

private theorem static {T : Op L} (h : Thread.Entry T u v) (hx : (x.val : ℤ) ∉ QPBXEncF.ndS T) :
    u x = v x := by
  by_contra he
  exact hx (QPBXBitsGeo.mem_img'.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,u,v,h,he⟩,rfl⟩)

theorem unary_load (pl : Config L) (A : Finset (List ℕ)) (p q : List ℕ)
    {k : QPBXT.UKind L} {o o' : Bool} {J I O : Finset ℤ} {a b : Config L}
    (h : Thread.Unary k J o u v a b o' I O) (hx : inert x k) :
    load pl x A q (p ++ [0]) a b ≤ load pl x A q p u v := by
  have he : a x = u x ∧ b x = v x := by
    cases k with
    | conj T => exact ⟨(static h.2.1 hx).symm,(static h.2.2.1 hx).symm⟩
    | _ => exact ⟨congrFun h.1 x, congrFun h.2.1 x⟩
  unfold load
  rw [weight_same pl x he.1 he.2]
  exact Nat.add_le_add le_rfl (credit_mono (List.prefix_append _ _))

theorem word_load (pl : Config L) (hn : Forks.Narrow A) (ht : Visible A q)
    {R : Fin (n+1) → Thread.Route L} {sd : ℕ → Bool} {a b : Fin (n+1) → Config L}
    {o : Bool} {g : QPBXEncF.Gd} {c S₀ z₀ z₀' S z z'} {f : QPBXTC.CLEx L} {fs : Fin n → QPBXTC.CLEx L}
    (hh : Thread.History R univ u v sd a b)
    (hf : Thread.Witness f o ∅ (Thread.child g 0) (a 0) (b 0))
    (hfs : ∀ i : Fin n, Thread.Witness (fs i) o ∅ (Thread.child g (i.val+1)) (a i.succ) (b i.succ))
    (hc : Clear x A q p (.word c S₀ z₀ z₀' f n S z z' fs))
    (i : Fin (n+1)) (he : p ++ [i.val] <+: q) :
    load pl x A q (p ++ [i.val]) (a i) (b i) ≤ load pl x A q p u v := by
  refine word pl x hn ht hh i he ?_
  intro j hj hm
  refine hc j (not_other he (Fin.val_ne_of_ne hj)) ?_
  cases j using Fin.cases with
  | zero => exact moves hf hm
  | succ k => exact moves (hfs k) hm

private theorem different {u v : Config L} : (x.val : ℤ) ∈ Thread.changeSet u v ↔ u x ≠ v x := by
  rw [Thread.changeSet,QPBXBitsGeo.mem_img']
  constructor
  · rintro ⟨y,hy,he⟩
    have : y = x := Fin.ext (by exact_mod_cast he)
    exact this ▸ (mem_filter.mp hy).2
  · exact fun hn => ⟨x,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩

theorem jump_at {a : QPBXTC.CLEx L} {τ : QPBXTC.CLEx L} {cells : QPCodex.CellRule.Cells L}
    {g : QPBXEncF.Gd} (he : p <+: q) (ht : atC τ p = some a)
    (hj : (x.val : ℤ) ∈ jumpSites τ.toL cells g q) :
    (x.val : ℤ) ∈ QPBXEncF.usubF a.toL := by
  obtain ⟨s,rfl⟩ := he
  unfold jumpSites at hj
  rw [QPBXEncG.atP_append _ _ _ _ (shadow _ _ ht)] at hj
  cases hh : QPBXEncG.atP a.toL s with
  | none => rw [hh] at hj; cases hj
  | some b =>
    rw [hh] at hj
    exact tracked _ _ hh (mem_inter.mp hj).2

theorem reading {b : QPBXTC.CLEx L} {W : Finset (Fin L)}
    (hs : (x.val : ℤ) ∈ QPBXEncF.usubF b.toL)
    (h : Thread.changeSet u v ∩ QPBXEncF.usubF b.toL =
      (Thread.changeSet u pl ∩ QPBXEncF.usubF b.toL) \ QPBXT.img W)
    (hz : x ∉ W → v x = pl x) : v x = pl x ∨ v x = u x := by
  by_cases hx : x ∈ W
  · right
    by_contra hn
    have hh : (x.val : ℤ) ∈ Thread.changeSet u v ∩ QPBXEncF.usubF b.toL :=
      mem_inter.mpr ⟨different.mpr (Ne.symm hn),hs⟩
    rw [h] at hh
    exact (mem_sdiff.mp hh).2 (QPBXBitsGeo.mem_img'.mpr ⟨x,hx,rfl⟩)
  · exact Or.inl (hz hx)

theorem jumping {b : QPBXTC.CLEx L} {W : Finset (Fin L)}
    {g : QPBXEncF.Gd} {cells : QPCodex.CellRule.Cells L} {τ : QPBXTC.CLEx L}
    (ht : atC τ p = some b) (hc : Thread.Connector b)
    (hw : Thread.Witness b false (Thread.changeSet u v) (Trace.focus g p) v v)
    (h : Thread.changeSet u v ∩ QPBXEncF.usubF b.toL =
      (Thread.changeSet u pl ∩ QPBXEncF.usubF b.toL) \ QPBXT.img W)
    (hj : (x.val : ℤ) ∈ jumpSites τ.toL cells g p) : u x ≠ pl x := by
  have he := Thread.jump_connector hc hw.program (cells p) (QPBXEncF.usubF τ.toL)
  simp only [Thread.jump,Trace.focus,List.append_nil,QPBXBitsGeo.img_empty,empty_union] at he
  simp only [jumpSites,shadow _ _ ht,he,h] at hj
  exact different.mp (mem_inter.mp (mem_sdiff.mp hj).1).1

end QAEncoder.Sides

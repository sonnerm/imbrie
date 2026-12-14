import imbrie.QAEncoderArrival
import imbrie.QAEncoderBits
import imbrie.QAEncoderFlow
import imbrie.QAEncoderNoCross

/-! # A rotation over a whole booking creates no slot charges

The incoming and outgoing changes outside the booking agree. On the
booking the mask keeps every tracked change. Thus the discrepancy is
invisible throughout the child and cancels immediately upon return.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel

namespace QAEncoder.Flat
open Trace
variable {L : ℕ} {U V W : Finset ℤ} {t s : Tape}

def Transparent (W : Finset ℤ) (t : Tape) : Prop :=
  ∀ E, Disjoint E W → residual t E = (0,E)

theorem Transparent.mono (h : Transparent W t) (hs : W ⊆ U) : Transparent U t :=
  fun E he => h E (he.mono_right hs)

theorem Transparent.append (h : Transparent W t) (hs : Transparent W s) : Transparent W (t ++ s) := by
  intro E he
  simp only [residual_append,h E he,hs E he,Nat.zero_add]

theorem Transparent.plain (W A : Finset ℤ) : Transparent W [Trace.plain A] := by
  intro E _
  have hh : symmDiff E (∅ : Finset ℤ) = E := by ext; simp [mem_symmDiff]
  rw [Trace.plain,Trace.residual,hh,Trace.residual]

theorem Transparent.read (T : Finset ℤ) (hs : V ⊆ W) : Transparent W [.read V T] := by
  intro E he
  have hd := he.mono_right hs
  simp only [Trace.residual,sdiff_eq_self_of_disjoint hd,disjoint_iff_inter_eq_empty.mp hd,
    QPBXEncFChk.hullLen_empty,Nat.zero_add]

theorem Transparent.slot (h : Transparent W t) (hs : V ⊆ W) (o : Bool) (T T' : Finset ℤ) :
    Transparent W (Trace.slot o V T T' t) :=
  (Transparent.read _ hs).append (h.append (Transparent.read _ hs))

theorem Transparent.coll (h : Transparent W t) (A : Finset ℤ) :
    Transparent W (Trace.coll A t) :=
  (Transparent.plain _ _).append (h.append (Transparent.plain _ _))

theorem Transparent.flat {m : ℕ} {ts : Fin m → Tape} (h : ∀ i, Transparent W (ts i)) :
    ∀ ks : List (Fin m), Transparent W (ks.flatMap ts)
  | [] => fun _ _ => rfl
  | i :: tail => (h i).append (Transparent.flat h tail)

def omitted (T : Op L) (N : Finset (Fin L)) (U R A : Finset ℤ) :=
  (A ∩ (U ∩ QPBXEncF.ndS T)) \ (A ∩ QPCodex.CellRule.mask T N U R)

theorem Transparent.rotate {T : Op L} {N : Finset (Fin L)} {R I O : Finset ℤ}
    (h : Transparent W t) (hd : Disjoint (omitted T N U R I) W)
    (he : omitted T N U R I = omitted T N U R O) :
    Transparent W (Trace.unary (.conj T) N U R I O t) := by
  intro E hE
  let D := omitted T N U R I
  have hx : Disjoint (symmDiff E D) W := by
    refine disjoint_left.mpr fun z hz hw => ?_
    rcases mem_symmDiff.mp hz with ⟨h₁,_⟩ | ⟨h₁,_⟩
    · exact disjoint_left.mp hE h₁ hw
    · exact disjoint_left.mp hd h₁ hw
  have hh : symmDiff (symmDiff E D) D = E := symmDiff_symmDiff_cancel_right D E
  have ht := h _ hx
  dsimp only [D,omitted] at ht
  unfold omitted at he
  rw [Trace.unary,Trace.port,Trace.port,← he,Trace.residual,residual_append,ht]
  change (0 + (0 : ℕ),symmDiff (symmDiff E D) D) = (0,E)
  rw [hh]

variable {B : Finset (Fin L)}

theorem full (hi : PKOutputs.IsInterval B) (hw : W.Nonempty) (hb : W ⊆ QPBXT.img B)
    (hr : W ⊆ V) : QPBXT.img B ⊆ QPCodex.CellRule.keptSites B V := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp hz
  obtain ⟨y,hy⟩ := hw
  obtain ⟨u,hu,rfl⟩ := QPBXBitsGeo.mem_img'.mp (hb hy)
  refine QPBXBitsGeo.mem_img'.mpr ⟨x,mem_filter.mpr ⟨hx,u,mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hr hy⟩,hu⟩,?_⟩,rfl⟩
  intro q hq hq'
  have ha : (x.val : ℤ) ∈ QPBXT.img B := QPBXBitsGeo.mem_img'.mpr ⟨_,hx,rfl⟩
  have hc := hb hy
  refine Launch.hull_inside hi Subset.rfl ?_
  rcases le_total (x.val : ℤ) u.val with hl | hl
  · exact Launch.hull_of_between ha hc (by omega) (by omega)
  · exact Launch.hull_of_between hc ha (by omega) (by omega)

private theorem mem_change (u v : Config L) (x : Fin L) :
    (x.val : ℤ) ∈ Thread.changeSet u v ↔ u x ≠ v x := by
  simp only [Thread.changeSet,QPBXBitsGeo.mem_img',mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (show y = x from Fin.ext (by exact_mod_cast he)) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem paired {u v x y : Config L} {T : Op L} {R : Finset ℤ}
    (hb : QPBXT.img B ⊆ QPCodex.CellRule.keptSites B R) (hu : bits U (v-u) ⊆ QPBXT.img B)
    (hx : bits U (y-x) ⊆ QPBXT.img B) :
    omitted T B U R (Thread.changeSet u x) = omitted T B U R (Thread.changeSet y v) := by
  ext w
  by_cases hw : w ∈ U ∩ QPBXEncF.ndS T
  · obtain ⟨z,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hw).2
    by_cases hz : (z.val : ℤ) ∈ QPBXT.img B
    · have hh := hb hz
      simp only [omitted,QPCodex.CellRule.mask,mem_sdiff,mem_inter,hh,and_true,and_not_self]
    have h₁ : u z = v z := by
      by_contra hn
      exact hz (hu ((mem_bits _ _ _).mpr ⟨sub_ne_zero.mpr (Ne.symm hn),(mem_inter.mp hw).1⟩))
    have h₂ : x z = y z := by
      by_contra hn
      exact hz (hx ((mem_bits _ _ _).mpr ⟨sub_ne_zero.mpr (Ne.symm hn),(mem_inter.mp hw).1⟩))
    simp only [omitted,mem_sdiff,mem_inter,QPCodex.CellRule.mask,mem_change,h₁,h₂,
      show v z ≠ y z ↔ y z ≠ v z from ne_comm]
  · simp only [omitted,mem_sdiff,mem_inter,mem_inter.not.mp hw,and_false,false_and]

theorem avoids {T : Op L} {R A : Finset ℤ} (hb : QPBXT.img B ⊆ QPCodex.CellRule.keptSites B R)
    (hw : W ⊆ QPBXT.img B) : Disjoint (omitted T B U R A) W := by
  refine disjoint_left.mpr fun z hz hw' => ?_
  obtain ⟨h,hne⟩ := mem_sdiff.mp hz
  exact hne (mem_inter.mpr ⟨(mem_inter.mp h).1,mem_inter.mpr ⟨(mem_inter.mp h).2,hb (hw hw')⟩⟩)

end QAEncoder.Flat

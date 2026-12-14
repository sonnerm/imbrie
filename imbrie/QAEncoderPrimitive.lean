import imbrie.QAEncoderBits
import imbrie.QAEncoderFlow

/-! # Correct ideal trace of a slot, rotation, leaf, or connector

The full rotation charge is its written part together with the omitted
part. A connector changes the incoming label only on its own slot union
and changes it back on leaving its diagonal history.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Trace
variable {L : ℕ} {U W : Finset ℤ} {p u v x y : Config L} {o : Bool}
    {S : Finset (Fin L)} {z z' : Config L} {t : Tape}

theorem realizes_slot {A : Thread.Route L} (hs : Thread.oriented o (Thread.Slot S z z' A) u v)
    (ht : Realizes U W p u v t) (hu : QPBXT.img S ⊆ U) :
    Realizes U (QPBXT.img S ∪ W) p u v
      (slot o (QPBXT.img S) (QPBXT.tgt S z p) (QPBXT.tgt S z' p) t) := by
  intro r hr
  have hi := hr.mono (subset_union_left (s₁ := QPBXT.img S) (s₂ := W))
  have ho := hi.transport hu v
  have h := ht r (hr.mono subset_union_right)
  cases o with
  | false => exact ⟨hi.charge hs.1, h.append ⟨ho.charge hs.2.1, rfl⟩⟩
  | true => exact ⟨hi.charge hs.2.1, h.append ⟨ho.charge hs.1, rfl⟩⟩

theorem empty_slot (o : Bool) (T T' : Finset ℤ) (ht : Realizes U W p u v t) :
    Realizes U W p u v (slot o ∅ T T' t) := by
  intro r hr
  exact ⟨QPBXEncFChk.chargeOf_empty _ _, (ht r hr).append ⟨QPBXEncFChk.chargeOf_empty _ _,rfl⟩⟩

private theorem clean_plain (J : Finset ℤ) (r : Label) :
    Clean [plain J] r (QPBXT.flipSet r J) := QPBXEncFChk.flipSet_empty _

private theorem clean_coll {J : Finset ℤ} {r q : Label}
    (h : Clean t (QPBXT.flipSet r J) q) : Clean (coll J t) r (QPBXT.flipSet q J) :=
  (clean_plain J r).append (h.append (clean_plain J q))

theorem zero_jump (ht : Realizes U W p u v t) :
    Realizes U W p u v (coll ∅ t) := by
  intro r hr
  have h : Clean t (QPBXT.flipSet r ∅) (QPBXT.flipSet r (bits U (v-u))) := by
    rw [QPBXEncFChk.flipSet_empty]
    exact ht r hr
  simpa only [QPBXEncFChk.flipSet_empty] using clean_coll h

theorem connector (ht : Realizes U W p y y t) :
    Realizes U W p x x (coll (Thread.changeSet x y ∩ W) t) := by
  intro r hr
  let J := Thread.changeSet x y ∩ W
  have he : Fits W p y (QPBXT.flipSet r J) := by
    have hf := hr.transport (U := W) Subset.rfl y
    rw [bits_diff] at hf
    exact hf
  have h := ht _ he
  rw [sub_self, bits_zero, QPBXEncFChk.flipSet_empty] at h
  have hc := clean_coll h
  rw [QPBXLabRec.flipSet_flipSet] at hc
  rwa [sub_self, bits_zero, QPBXEncFChk.flipSet_empty]

private theorem entry_diff {T : Op L} (U : Finset ℤ) (h : Thread.Entry T u v) :
    Thread.changeSet u v ∩ (U ∩ QPBXEncF.ndS T) = bits U (v-u) := by
  rw [bits_diff]
  ext b
  constructor
  · exact fun hb => mem_inter.mpr ⟨(mem_inter.mp hb).1, (mem_inter.mp (mem_inter.mp hb).2).1⟩
  · intro hb
    obtain ⟨hc, hu⟩ := mem_inter.mp hb
    refine mem_inter.mpr ⟨hc, mem_inter.mpr ⟨hu, ?_⟩⟩
    obtain ⟨i,hi,rfl⟩ := QPBXBitsGeo.mem_img'.mp hc
    exact QPBXBitsGeo.mem_img'.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u,v,h,(mem_filter.mp hi).2⟩,rfl⟩

private theorem diff_symm (u v : Config L) : Thread.changeSet v u = Thread.changeSet u v := by
  unfold Thread.changeSet
  congr 1
  ext x
  simp [ne_comm]

theorem realizes_leaf {T : Op L} (h : Thread.oriented o (Thread.Entry T) u v) :
    Realizes U W p u v [plain (Thread.changeSet u v ∩ (U ∩ QPBXEncF.ndS T))] := by
  intro r _
  have he : Thread.changeSet u v ∩ (U ∩ QPBXEncF.ndS T) = bits U (v-u) := by
    cases o with
    | false => exact entry_diff U h
    | true =>
      rw [← diff_symm u v, entry_diff U h, bits_diff, bits_diff, diff_symm]
  rw [he]
  exact clean_plain _ r

private theorem xor_parts (r : Label) {A K : Finset ℤ} (h : K ⊆ A) :
    QPBXT.flipSet (QPBXT.flipSet r K) (A \ K) = QPBXT.flipSet r A := by
  funext z
  by_cases hz : z ∈ K
  · simp [QPBXT.flipSet, hz, h hz]
  · simp [QPBXT.flipSet, hz]

theorem realizes_port {T : Op L} (N : Finset (Fin L)) (R : Finset ℤ)
    (h : Thread.oriented o (Thread.Entry T) u v) :
    Realizes U W p u v [port T N U R (Thread.changeSet u v)] := by
  intro r _
  let B := Thread.changeSet u v
  have hk : B ∩ QPCodex.CellRule.mask T N U R ⊆ B ∩ (U ∩ QPBXEncF.ndS T) := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).1⟩
  have hf : QPBXT.flipSet r (B ∩ (U ∩ QPBXEncF.ndS T)) = QPBXT.flipSet r (bits U (v-u)) := by
    have he := realizes_leaf (U := U) (W := ∅) (p := p) h r (by intro s hs; cases hs)
    exact (QPBXEncFChk.flipSet_empty _).symm.trans he
  exact (xor_parts r hk).trans hf

theorem realizes_unary {k : QPBXT.UKind L} {J I O : Finset ℤ} {o' : Bool}
    (h : Thread.Unary k J o u v x y o' I O)
    (N : Finset (Fin L)) (R : Finset ℤ)
    (ht : Realizes U W p x y t) (hu : W ⊆ U) :
    Realizes U W p u v (unary k N U R I O t) := by
  cases k with
  | conj T =>
    obtain ⟨_,ha,hb,rfl,rfl⟩ := h
    have hi : Realizes U W p u x [port T N U R (Thread.changeSet u x)] :=
      realizes_port (o := false) N R ha
    have ho : Realizes U W p y v [port T N U R (Thread.changeSet y v)] :=
      realizes_port (o := true) N R hb
    exact hi.seq (ht.seq ho hu) hu
  | _ =>
    obtain ⟨rfl,rfl,_⟩ := h
    exact ht

end QAEncoder.Trace

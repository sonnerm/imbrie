import imbrie.QAEncoderDigitMass
import imbrie.QAEncoderDigitBill
import imbrie.QAEncoderSlots

/-! Charge every jump and leaf offset to a local interval. In a word,
only the seed can inherit the outside cursor. Each colleague has a
canonical anchor inside its own shell. A carrier can inherit the
cursor for a connector with no anchor. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Digits
open Thread
variable {L m : ℕ} {H : Finset ℤ} {c : ℤ}

def size (H : Finset ℤ) := QPT2Cat.nbits (QPBXFlow.hullLen H)
def start (a : QPBXTC.CLEx L) (c : ℤ) := (QPBXW3.anch a.toL).getD c

theorem port_bound {D : Finset ℤ} (hc : c ∈ H) (hd : D ⊆ H) :
    QPBXFlowBits.bitsF (QPBXT.portOf c D) ≤ size H := by
  unfold QPBXT.portOf
  split
  · rename_i h
    rw [QPBXFlowBits.bitsF_port]
    exact QPBXFlowBits.nbits_mono (QPBXEncFBits.hull_gap (hd (min'_mem _ h)) hc)
  · rw [QPBXFlowBits.bitsF_port]
    simp [QPT2Cat.nbits]

private theorem anchor_mem {U : Finset ℤ} :
    ∀ (a : QPBXT.LEx L), QR3P.loc U a ⊆ H → c ∈ H → (QPBXW3.anch a).getD c ∈ H
  | .opq _, _, hc => hc
  | .un _ S _ _ a, hh, hc => by
    rw [QR3P.loc,union_subset_iff] at hh
    rw [QPBXW3.anch]
    split
    · rename_i h; exact hh.1 (min'_mem _ h)
    · exact anchor_mem a hh.2 hc
  | .word _ S _ _ a _ _ _ _ _, hh, hc => by
    rw [QR3P.loc,union_subset_iff,union_subset_iff] at hh
    rw [QPBXW3.anch]
    split
    · rename_i h; exact hh.1.1 (min'_mem _ h)
    · exact anchor_mem a hh.1.2 hc

/-- An extra offset for the seed. In the noncanonical case we also
reserve two connector jumps and their two seed offsets. -/
def extra (a : QPBXTC.CLEx L) (H : Finset ℤ) (c : ℤ) : ℕ :=
  if start a c = c then (if Colleague a then 0 else size H) else 4 * size H

theorem extra_le (a : QPBXTC.CLEx L) (H : Finset ℤ) (c : ℤ) :
    extra a H c ≤ 4 * size H := by unfold extra; split_ifs <;> omega

theorem extra_start (a : QPBXTC.CLEx L) (H : Finset ℤ) (c : ℤ) :
    extra a H (start a c) ≤ size H := by
  have he : start a (start a c) = start a c := by
    unfold start; cases QPBXW3.anch a.toL <;> rfl
  rw [extra,ite_eq_left he]
  split <;> omega

theorem start_mem {U : Finset ℤ} {a : QPBXTC.CLEx L} (hl : QR3P.loc U a.toL ⊆ H) (hc : c ∈ H) :
    start a c ∈ H := anchor_mem a.toL hl hc

theorem blank (c : ℤ) : QPCodex.ShellAddress.entry ∅ c = c := by simp [QPCodex.ShellAddress.entry]

variable (U : Finset ℤ) (g : QPBXEncF.Gd)

def Layout (a : QPBXTC.CLEx L) : Prop :=
  ∀ (pos : List ℕ) (H : Finset ℤ) (c : ℤ), QR3P.loc U a.toL ⊆ H → c ∈ H →
    (if Colleague a then size (QR3P.loc U a.toL) else 0) +
      bill U g a.toL pos c ≤ 9 * digits U a + extra a H c

theorem Layout.bound {a : QPBXTC.CLEx L} (ha : Layout U g a) (pos : List ℕ)
    (hl : QR3P.loc U a.toL ⊆ H) (hc : c ∈ H) :
    bill U g a.toL pos c ≤ 9 * digits U a + extra a H c :=
  (Nat.le_add_left _ _).trans (ha pos _ _ hl hc)

theorem Layout.canonical {a : QPBXTC.CLEx L} (ha : Layout U g a) (pos : List ℕ)
    (hl : QR3P.loc U a.toL ⊆ H) (hc : c ∈ H) :
    bill U g a.toL pos (start a c) ≤ 9 * digits U a + size H :=
  (Layout.bound U g ha pos hl (start_mem hl hc)).trans (Nat.add_le_add le_rfl (extra_start _ _ _))


theorem hop_bound (pos : List ℕ) {a : QPBXTC.CLEx L} (hl : QR3P.loc U a.toL ⊆ H) (hc : c ∈ H) :
    hop g pos c ∅ a.toL ≤ size H := by
  rw [hop, QPBXBitsGeo.img_empty, empty_union]
  exact port_bound hc (inter_subset_right.trans ((QR3P.usubF_sub_loc U _).trans hl))

theorem opaque_layout (e : QPBXTC.CEx L) : Layout U g (.opq e) := by
  intro pos H c hl hc
  have hh := port_bound hc (inter_subset_right.trans
    (show U ∩ QPBXEncF.ndS (QPBXT.TEx.teval (QPBXTC.CEx.toT e)) ⊆ H from hl))
    (D := g.chI pos ∩ (U ∩ QPBXEncF.ndS (QPBXT.TEx.teval (QPBXTC.CEx.toT e))))
  simpa only [QPBXTC.CLEx.toL, bill, digits, Nat.mul_zero,Nat.zero_add,extra,start,
    QPBXW3.anch,Option.getD_none,ite_true,Colleague,↓reduceIte] using hh

theorem unary (k : QPBXT.UKind L) (z z' : Config L) {a : QPBXTC.CLEx L} (ha : Layout U g a) :
    Layout U g (.un k ∅ z z' a) := by
  intro pos H c hl hc
  simp only [QPBXTC.CLEx.toL,QR3P.loc,QPBXBitsGeo.img_empty,empty_union] at hl
  simp only [QPBXTC.CLEx.toL,bill,QPBXBitsGeo.img_empty,blank,digits,Colleague,↓reduceIte,Nat.zero_add]
  refine (Layout.bound U g ha _ hl hc).trans (Nat.add_le_add le_rfl ?_)
  have he : start (.un k ∅ z z' a) c = start a c := by
    simp [start,QPBXTC.CLEx.toL,QPBXW3.anch,QPBXBitsGeo.img_empty]
  rw [extra,extra,he]
  have hno : ¬ Colleague (.un k ∅ z z' a) := id
  rw [ite_eq_right hno]
  split_ifs <;> omega


variable {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder}
local notation "Tree" => QPBXTCStruct.CLT (QPBXTCStruct.RunSh F γ ω L)

theorem shell_slot (site : Fin L) {σ : QPBXT.SInfo L} {cc κ S z z'} {a : QPBXTC.CLEx L}
    {nums : Fin m → QPBXTC.NumD L} {T y y' as}
    (hs : Tree (.shell σ cc κ S z z' a m nums T y y' as)) :
    (QPBXT.img S).Nonempty ∧ m ≤ 2 := by
  obtain ⟨he,j,i,t,hσ,_,hm,_⟩ := hs.1
  rw [he,hσ]
  exact ⟨QPBXBitsGeo.img_nonempty (QPBXW3.winS_nonempty _ _ _ _ site),
    hm.le.trans (ShellIx.conns_length t)⟩

theorem shell_start (σ : QPBXT.SInfo L) (cc κ S z z') (a : QPBXTC.CLEx L) (nums : Fin m → QPBXTC.NumD L)
    (T y y' as) (hn : (QPBXT.img S).Nonempty) (c : ℤ) :
    start (.shell σ cc κ S z z' a m nums T y y' as) c = (QPBXT.img S).min' hn := by
  simp [start, QPBXTC.CLEx.toL, QPBXW3.anch, QPBXBitsGeo.img_empty, hn]

theorem colleague (site : Fin L) {a : QPBXTC.CLEx L} (ha : Layout U g a) (h : Colleague a)
    (hs : Tree a) (pos : List ℕ) (c : ℤ) :
    hop g pos (start a c) ∅ a.toL + bill U g a.toL pos (start a c) ≤ 9 * digits U a := by
  have hx : start a c ∈ QR3P.loc U a.toL := by
    cases a with
    | shell σ cc κ S z z' a m nums T y y' as =>
      rw [shell_start _ _ _ _ _ _ _ _ _ _ _ _ (shell_slot site hs).1]
      exact mem_union_left _ (mem_union_right _ (mem_union_left _ (min'_mem _ _)))
    | _ => cases h
  have he : start a (start a c) = start a c := by
    unfold start; cases QPBXW3.anch a.toL <;> rfl
  have ht := ha pos _ _ (Subset.refl _) hx
  rw [ite_eq_left h,extra,ite_eq_left he,ite_eq_left h,Nat.add_zero] at ht
  exact (Nat.add_le_add (hop_bound U g pos (Subset.refl _) hx) le_rfl).trans ht

theorem layout_word (site : Fin L) (cc : ℝ) (z₀ z₀' : Config L) {a : QPBXTC.CLEx L}
    (z z' : Fin m → Config L) (as : Fin m → QPBXTC.CLEx L)
    (h : Layout U g a) (hk : ∀ i, Layout U g (as i))
    (hs : ∀ i, Tree (as i)) (hw : ∀ i, Colleague (as i)) :
    Layout U g (.word cc ∅ z₀ z₀' a m (fun _ => ∅) z z' as) := by
  intro pos H c hl hc
  have ha : QR3P.loc U a.toL ⊆ H := subset_union_right.trans (subset_union_left.trans hl)
  have h₀ := Layout.canonical U g h (pos ++ [0]) ha hc
  have h₁ := sum_le_sum (s := @univ (Fin m) _) fun i _ =>
    colleague U g site (hk i) (hw i) (hs i) (pos ++ [i.val+1]) c
  rw [← mul_sum] at h₁
  have he : size H ≤ extra (.word cc ∅ z₀ z₀' a m (fun _ => ∅) z z' as) H c := by
    simp only [extra,Colleague,↓reduceIte]
    split <;> omega
  simp only [QPBXTC.CLEx.toL,Colleague,↓reduceIte,Nat.zero_add,bill,QPBXEncFInj.ancW,QPBXBitsGeo.img_empty,
    Finset.not_nonempty_empty,↓reduceDIte,Fin.cases_zero,Fin.cases_succ,blank,digits]
  unfold start at h₀ h₁
  omega

end QAEncoder.Digits

import imbrie.CrowdedPrefix
import imbrie.LLAStepEmbed
import imbrie.RecordStageWords

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open Birth.Geometry (Ival)
open RecordStage
open Prefix
variable {L : ℕ}

/-- Kernel form of tensor support: no exterior transition, with identical exterior
labels freely replaceable in both indices. -/
structure Entries (S : Finset (Fin L)) (A : Op L) : Prop where
  zero : ∀ s t, (¬∀ i ∉ S, s i = t i) → A s t = 0
  splice : ∀ s t, (∀ i ∉ S, s i = t i) → ∀ w, A (MBL.splice S s w) (MBL.splice S t w) = A s t

theorem Entries.support {S : Finset (Fin L)} {A : Op L} (h : Entries S A) : MFI.SupportedOn S A := by
  have fixed : localize S A = A := by
    ext s t
    by_cases eq : ∀ i ∉ S, s i = t i
    · simp only [localize,Matrix.of_apply,ite_eq_left eq,h.splice s t eq,Finset.sum_const,
        Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      push_cast
      rw [← mul_pow,inv_mul_cancel₀ (two_ne_zero),one_pow,one_mul]
    · simp [localize,eq,h.zero s t eq]
  exact fixed ▸ MFI.supportedOn_localize S A

theorem entries_of_support {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) : Entries S A := by
  constructor
  · intro s t ne
    push Not at ne
    obtain ⟨i,hi,neq⟩ := ne
    exact LLAStep.supported_entry_zero h hi neq
  · intro s t eq w
    have f (a : Config L) : LLAStep.reset Sᶜ w a = splice S a w := by
      funext i; by_cases hi : i ∈ S <;> simp [LLAStep.reset,splice,hi]
    simpa only [f] using (LLAStep.supported_entry_reset h w Sᶜ (by simp) s t eq).symm

theorem diagonal_reads {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A)
    (s t : Config L) (same : ∀ i ∈ S, s i = t i) : A s s = A t t := by
  have eq : splice S s t = t := by funext i; by_cases hi : i ∈ S <;> simp [splice,hi,same]
  simpa only [eq] using ((entries_of_support h).splice s s (by simp) t).symm

theorem diagonal_supported {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) :
    MFI.SupportedOn S (diagonal A.diag) := by
  apply Entries.support
  constructor
  · intro s t fail
    exact diagonal_apply_ne _ (fun eq => fail (by simp [eq]))
  · intro s t same w
    by_cases eq : s = t
    · subst t; simp only [diagonal_apply_eq,Matrix.diag_apply]
      exact (entries_of_support h).splice s s same w
    · have ne : splice S s w ≠ splice S t w := by
        intro e
        apply eq; funext i
        by_cases hi : i ∈ S
        · simpa [splice,hi] using congrFun e i
        · exact same i hi
      simp [diagonal_apply_ne _ ne,diagonal_apply_ne _ eq]

theorem sector_support {b} (x : Term L b) (S : Finset (Fin L))
    (read : ∀ i, InBuffer x.visit i → i ∈ S) :
    MFI.SupportedOn S x.value := by
  have out (i : Fin L) (hi : i ∉ S) : x.flip i = 0 := by
    apply x.inside
    intro mem; apply hi; apply read
    obtain ⟨a,b⟩ := mem; unfold InBuffer; constructor <;> omega
  apply Entries.support
  constructor
  · intro s t fail
    have ne : t ≠ s+x.flip := by rintro rfl; apply fail; intro i hi; simp [out i hi]
    simp [Term.value,GraphRotation.op,ne]
  · intro s t same w
    have eq : splice S t w = splice S s w + x.flip ↔ t = s+x.flip := by
      constructor
      · intro e; funext i
        by_cases hi : i ∈ S
        · simpa [splice,hi] using congrFun e i
        · simp [out i hi,same i hi]
      · rintro rfl; funext i
        by_cases hi : i ∈ S
        · simp [splice,hi]
        · simp [splice,hi,out i hi]
    have rr := x.reads (splice S s w) s (fun i hi => by simp [splice,read i hi])
    simp [Term.value,GraphRotation.op,eq,rr]

theorem buffered (o : ℤ) (I : Ival) (i : Fin L) (hi : InBuffer I i) :
    i ∈ (ScaleRun.FullBox.footprint o L I).chainSites o L := by
  apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
  have := i.isLt
  simp only [ScaleRun.FullBox.footprint,Ival.pad,Ival.clip,Ival.ofEnds,Ival.Mem,Ival.hi] at *
  unfold InBuffer Ival.hi at hi
  constructor <;> omega

theorem Occ.support {d : Setup} {b} (x : Occ d L b) (u w : Disorder) :
    MFI.SupportedOn ((x.record u).supp.ival.chainSites d.o L) ((x.record u).expr w) := by
  apply sector_support
  intro i hi
  apply buffered
  simpa only [(x.localAt u w).visit] using hi

def Occ.word {d : Setup} {b} (x : Occ d L b) (u : Disorder) : Words.Word d.o L :=
  ⟨x.record u,x.support u⟩

end ImbrieModel.CrowdedRun

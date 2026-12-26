module
public import AKS701.Column

@[expose] public section
/-!
# A non-dyadic base for a narrow arrival

The list is N22L107D12 in Bert Dobbelaere's catalogue:
https://bertdobbelaere.github.io/sorting_networks.html#N22L107D12
The actual Boolean cases and depth are checked inside Lean.
-/
namespace AKS701

def twentyTwo : ComparatorNetwork 22 :=
  ⟨[⟨0,1,by decide⟩, ⟨2,3,by decide⟩, ⟨4,5,by decide⟩, ⟨6,7,by decide⟩, ⟨8,9,by decide⟩, ⟨10,11,by decide⟩, ⟨12,13,by decide⟩, ⟨14,15,by decide⟩, ⟨16,17,by decide⟩, ⟨18,19,by decide⟩, ⟨20,21,by decide⟩,
    ⟨0,2,by decide⟩, ⟨1,3,by decide⟩, ⟨4,6,by decide⟩, ⟨5,7,by decide⟩, ⟨8,10,by decide⟩, ⟨11,13,by decide⟩, ⟨14,16,by decide⟩, ⟨15,17,by decide⟩, ⟨18,20,by decide⟩, ⟨19,21,by decide⟩,
    ⟨0,4,by decide⟩, ⟨1,5,by decide⟩, ⟨2,6,by decide⟩, ⟨3,7,by decide⟩, ⟨8,12,by decide⟩, ⟨9,13,by decide⟩, ⟨14,18,by decide⟩, ⟨15,19,by decide⟩, ⟨16,20,by decide⟩, ⟨17,21,by decide⟩,
    ⟨0,14,by decide⟩, ⟨1,15,by decide⟩, ⟨2,18,by decide⟩, ⟨3,19,by decide⟩, ⟨4,16,by decide⟩, ⟨5,17,by decide⟩, ⟨6,20,by decide⟩, ⟨7,21,by decide⟩, ⟨9,11,by decide⟩, ⟨10,12,by decide⟩,
    ⟨0,8,by decide⟩, ⟨2,10,by decide⟩, ⟨4,14,by decide⟩, ⟨5,12,by decide⟩, ⟨6,15,by decide⟩, ⟨7,17,by decide⟩, ⟨9,16,by decide⟩, ⟨11,19,by decide⟩, ⟨13,21,by decide⟩,
    ⟨1,9,by decide⟩, ⟨2,4,by decide⟩, ⟨3,16,by decide⟩, ⟨5,18,by decide⟩, ⟨6,10,by decide⟩, ⟨7,13,by decide⟩, ⟨8,14,by decide⟩, ⟨11,15,by decide⟩, ⟨12,20,by decide⟩, ⟨17,19,by decide⟩,
    ⟨1,8,by decide⟩, ⟨3,11,by decide⟩, ⟨4,5,by decide⟩, ⟨7,12,by decide⟩, ⟨9,14,by decide⟩, ⟨10,18,by decide⟩, ⟨13,20,by decide⟩, ⟨16,17,by decide⟩,
    ⟨1,2,by decide⟩, ⟨3,5,by decide⟩, ⟨4,8,by decide⟩, ⟨6,9,by decide⟩, ⟨7,11,by decide⟩, ⟨10,14,by decide⟩, ⟨12,15,by decide⟩, ⟨13,17,by decide⟩, ⟨16,18,by decide⟩, ⟨19,20,by decide⟩,
    ⟨2,4,by decide⟩, ⟨3,6,by decide⟩, ⟨5,9,by decide⟩, ⟨7,10,by decide⟩, ⟨11,14,by decide⟩, ⟨12,16,by decide⟩, ⟨15,18,by decide⟩, ⟨17,19,by decide⟩,
    ⟨3,4,by decide⟩, ⟨5,7,by decide⟩, ⟨6,8,by decide⟩, ⟨9,11,by decide⟩, ⟨10,12,by decide⟩, ⟨13,15,by decide⟩, ⟨14,16,by decide⟩, ⟨17,18,by decide⟩,
    ⟨5,6,by decide⟩, ⟨7,8,by decide⟩, ⟨9,10,by decide⟩, ⟨11,12,by decide⟩, ⟨13,14,by decide⟩, ⟨15,16,by decide⟩,
    ⟨4,5,by decide⟩, ⟨6,7,by decide⟩, ⟨8,9,by decide⟩, ⟨10,11,by decide⟩, ⟨12,13,by decide⟩, ⟨14,15,by decide⟩, ⟨16,17,by decide⟩]⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem twentyTwo_depth : twentyTwo.depth = 12 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem twentyTwo_sorts : twentyTwo.Sorts := by
  apply Packed.sorted (n := 21)
  decide +kernel

def base22 : Sorter 22 12 :=
  ⟨twentyTwo, twentyTwo_depth.le, twentyTwo_sorts⟩

end AKS701

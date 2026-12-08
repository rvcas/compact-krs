// Wrapper module exposing top-cell-arity `[[end]]` predicates for standalone
// `kink-flow` (`kink-flow check` / `kink-flow compare`), keeping `definition.k`
// untouched as emitted directly by `compact-zkir-krs`.

requires "definition.k"

module COMPACT-ZKIR-KINK
  imports COMPACT-ZKIR

  syntax Bool ::= "compactFinished" "("
      KCell "," ModeCell "," DeclsCell "," ResultCell "," ZkirCell "," StatusCell
    ")" [function, total, symbol(compactFinished)]

  rule compactFinished (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell , _:ZkirCell ,
      <status> # done </status>
    ) => true [label(compact-zkir-kink-finished)]
  rule compactFinished (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell , _:ZkirCell ,
      _:StatusCell
    ) => false [owise, label(compact-zkir-kink-finished-owise)]

  syntax Bool ::= "compactRefused" "("
      KCell "," ModeCell "," DeclsCell "," ResultCell "," ZkirCell "," StatusCell
    ")" [function, total, symbol(compactRefused)]

  rule compactRefused (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell , _:ZkirCell ,
      <status> # refused ( _:String ) </status>
    ) => true [label(compact-zkir-kink-refused)]
  rule compactRefused (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell , _:ZkirCell ,
      _:StatusCell
    ) => false [owise, label(compact-zkir-kink-refused-owise)]
endmodule

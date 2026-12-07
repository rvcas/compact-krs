// Wrapper module exposing top-cell-arity `[[end]]` predicates for standalone
// `kink-flow` (`kink-flow check` / `kink-flow compare`), keeping `definition.k`
// untouched as emitted directly by `compact-krs`.

requires "definition.k"

module COMPACT-KINK
  imports COMPACT

  syntax Bool ::= "compactFinished" "("
      KCell "," ModeCell "," DeclsCell "," ResultCell "," StatusCell
    ")" [function, total, symbol(compactFinished)]

  rule compactFinished (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell ,
      <status> # done </status>
    ) => true [label(compact-kink-finished)]
  rule compactFinished (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell ,
      _:StatusCell
    ) => false [owise, label(compact-kink-finished-owise)]

  syntax Bool ::= "compactRefused" "("
      KCell "," ModeCell "," DeclsCell "," ResultCell "," StatusCell
    ")" [function, total, symbol(compactRefused)]

  rule compactRefused (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell ,
      <status> # refused ( _:String ) </status>
    ) => true [label(compact-kink-refused)]
  rule compactRefused (
      _:KCell , _:ModeCell , _:DeclsCell , _:ResultCell ,
      _:StatusCell
    ) => false [owise, label(compact-kink-refused-owise)]
endmodule

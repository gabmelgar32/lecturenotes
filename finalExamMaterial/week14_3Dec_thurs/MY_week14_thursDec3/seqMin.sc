// #Sireum #Logika

//∀ ∃

import org.sireum._

//return the smallest element in list
def min(list: ZS): Z = {
    //contract?
    Contract(
        //the var small variable is set to list(0) so we need list.size to be not empty otherwise we check a non-existing value
        Requires(list.size > 0),
        //no modifies
        Ensures(
            //what i am returning is less than or equal to all elements and is in the list
            All(0 until list.size)(k=>(Res[Z]<=list(k))),
            //what i am returning is an element in the list
            Exists(0 until list.size)(k=>(Res[Z] == list(k)))
        )
    )

    var small: Z = list(0)
    var i: Z = 1
    
    while (i < list.size) {
        //invariant?
        Invariant(
            Modifies(i, small),
            i >= 1,
            i<=list.size,
            //dont need to say that size doesnt change becasue we are not changing the sequence

            All(0 until i)(k=>(small <= list(k))),
            Exists(0 until i)(k=>(small == list(k)))
        )

        if (list(i) < small) {
            small = list(i)
        }
        i = i + 1
    }

    return small
}

////////////// Calling code ///////////////////

var test: ZS = ZS(8,1,0,10,9,2,0)
var testMin: Z = min(test)

//what should testMin be?
assert(testMin == 0)
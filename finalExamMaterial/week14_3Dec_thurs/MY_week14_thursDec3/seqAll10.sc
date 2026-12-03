// #Sireum #Logika

import org.sireum._

//set all elements to 10
def all10(nums: ZS): Unit = {
  //function contract?
  Contract(
    //requires(usually have to worry about if its empty or out of bounds. This case there is nothign required.)
    //after requires we always need modies
    Modifies(nums),
    Ensures(
      //describe all the values in nums at the end of the function
      //until is exclusive
      //if we are doing somehting with the base elements or changing them then we would use IN keyword
      All(0 until nums.size)(k=>nums(k) == 10 )
    )

  )

  var i: Z = 0
  while (i < nums.size) {
    //loop invariant block?
    Invariant(
      Modifies(i, nums),
      //bound the loop counter(aka...i)
      i>=0,
      i<=nums.size,
      //with the sequence size we need to say the size of the sequence doesn't change
      nums.size == In(nums).size,
      //say what has changed in the sequence
      All(0 until i)(k => (nums(k) == (nums)(k)== 10))
      //do have to say wha tis unchanged since we are relying on the intial values

    )

    nums(i) = 10
    i = i + 1
  }
}

///////////////////////////

var test: ZS = ZS(4,1,3,8,10,2)

all10(test)

//what do we want to assert?
assert(test == ZS(10,10,10,10,10,10))
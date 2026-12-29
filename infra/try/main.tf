# A made-up folder: it changes nothing in Azure. It is here to try "Approve your own Terraform plan".
terraform {
  required_version = ">= 1.9"
}

variable "size" {
  type    = string
  default = "6"
}

resource "terraform_data" "orders" {
  input = var.size
}

resource "terraform_data" "password" {
  input = sensitive("made-up-1")
}
